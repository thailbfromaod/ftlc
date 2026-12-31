// MIT License, see LICENSE
// Copyright (c) 2026 Rysana, Inc.

#pragma once

// Post-emission AArch64 machine-code verifier (enabled only under -DFTL_CHECKED).
// Performs an O(N) decode and CFG worklist pass over each generated function to
// prove structural, ABI, stack-alignment, stack-protector, PAC-RET, and BTI
// invariants before linking.

struct A64JumpTableInfo {
    u32 start = 0, end = 0; // byte range [start, end) of inline jump-table words
    Vec<u32> targets;       // byte offsets of target blocks for this table
};

struct A64VerifyInfo {
    const char* name = "?";
    const Vec<u32>* code = nullptr;
    const Vec<CallFix>* calls = nullptr;
    const Vec<A64JumpTableInfo>* jt_tables = nullptr;
    const IR::Function* ssp_fail = nullptr;
    bool ssp = false;
    bool pac_ret = false;
    bool bti = false;
    bool has_inline_asm = false;
};

static inline i64 a64_sext(u32 v, u32 bits) {
    u32 shift = 64 - bits;
    return i64(u64(v) << shift) >> shift;
}

static void verify_a64_function(const A64VerifyInfo& info) {
    const Vec<u32>& code = *info.code;
    const usize n = code.size();
    if (n == 0) fatal("internal: a64 verify ({}): empty function body", info.name);

    Vec<u8> is_data(n, 0);
    if (info.jt_tables) {
        for (const A64JumpTableInfo& jt : *info.jt_tables) {
            if ((jt.start & 3) || (jt.end & 3) || jt.start > jt.end || jt.end / 4 > n)
                fatal("internal: a64 verify ({}): invalid jump-table range [{}, {})", info.name, jt.start, jt.end);
            for (u32 p = jt.start / 4; p < jt.end / 4; ++p) is_data[p] = 1;
        }
    }
    if (is_data[0]) fatal("internal: a64 verify ({}): offset 0 marked as jump-table data", info.name);

    // 1 = external call/tail-call, 2 = call to __stack_chk_fail (noreturn)
    Vec<u8> ext_call(n, 0);
    u32 ssp_fail_calls = 0;
    if (info.calls) {
        for (const CallFix& c : *info.calls) {
            if ((c.at & 3) || c.at / 4 >= n || is_data[c.at / 4])
                fatal("internal: a64 verify ({}): call relocation at invalid offset {}", info.name, c.at);
            u32 w = code[c.at / 4];
            if (w >> 26 != 0x05 && w >> 26 != 0x25)
                fatal("internal: a64 verify (%s): call relocation at offset %u is not B/BL (0x%08x)", info.name, c.at, w);
            bool is_fail = info.ssp_fail && c.target == info.ssp_fail;
            ext_call[c.at / 4] = is_fail ? 2 : 1;
            ssp_fail_calls += is_fail;
        }
    }

    // Check 1: Entry PAC-RET and BTI landing pads.
    if (info.pac_ret) {
        if (code[0] != paciasp())
            fatal("internal: a64 verify (%s): PAC-RET function does not start with paciasp (0x%08x)", info.name, code[0]);
    } else if (info.bti) {
        if (code[0] != bti_c() && code[0] != bti_jc() && code[0] != paciasp())
            fatal("internal: a64 verify (%s): BTI function does not start with bti c/jc or paciasp (0x%08x)", info.name, code[0]);
    }
    if (info.bti && info.jt_tables) {
        for (const A64JumpTableInfo& jt : *info.jt_tables) {
            for (u32 off : jt.targets) {
                if ((off & 3) || off / 4 >= n || is_data[off / 4])
                    fatal("internal: a64 verify ({}): invalid jump-table target offset {}", info.name, off);
                u32 w = code[off / 4];
                if (w != bti_j() && w != bti_jc())
                    fatal("internal: a64 verify (%s): BTI jump-table target at +%u lacks bti j (0x%08x)", info.name, off, w);
            }
        }
    }

    // Check 2 & 3: Linear instruction validation (branches, BTI br reg, AAPCS64 Q8-Q15 & saved regs, SSP markers).
    u32 saved_gpr = 0, restored_gpr = 0, saved_fpr = 0, restored_fpr = 0;
    bool has_exit = false, has_ssp_eor = false, has_ssp_load = false;
    auto check_target = [&](usize pc, i64 target, const char* kind) {
        if (target < 0 || usize(target) >= n || is_data[usize(target)])
            fatal("internal: a64 verify ({}): {} at +{} targets invalid word {} (size {})", info.name, kind, pc * 4, target, n);
    };
    auto track_stack_save = [&](bool load, bool fp, u32 reg) {
        if (fp) {
            if (reg >= 8 && reg <= 15) (load ? restored_fpr : saved_fpr) |= 1u << reg;
        } else {
            if (reg >= 19 && reg <= 28) (load ? restored_gpr : saved_gpr) |= 1u << reg;
        }
    };

    for (usize pc = 0; pc < n; ++pc) {
        if (is_data[pc]) continue;
        u32 w = code[pc];

        // Internal branches & ADR bounds.
        if (w >> 26 == 0x05) {
            if (ext_call[pc]) has_exit = true;
            else check_target(pc, i64(pc) + a64_sext(w & 0x03FFFFFFu, 26), "b");
        } else if (w >> 26 == 0x25) {
            if (!ext_call[pc]) check_target(pc, i64(pc) + a64_sext(w & 0x03FFFFFFu, 26), "bl");
        } else if ((w & 0xFF000010u) == 0x54000000u) {
            check_target(pc, i64(pc) + a64_sext((w >> 5) & 0x7FFFFu, 19), "b.cond");
        } else if ((w & 0x7E000000u) == 0x34000000u) {
            check_target(pc, i64(pc) + a64_sext((w >> 5) & 0x7FFFFu, 19), "cbz/cbnz");
        } else if ((w & 0x7E000000u) == 0x36000000u) {
            check_target(pc, i64(pc) + a64_sext((w >> 5) & 0x3FFFu, 14), "tbz/tbnz");
        } else if ((w & 0x9F000000u) == 0x10000000u) {
            i64 imm = a64_sext(((w >> 5) & 0x7FFFFu) << 2 | ((w >> 29) & 3u), 21);
            i64 tb = i64(pc * 4) + imm;
            if (tb < 0 || u64(tb) > u64(n) * 4)
                fatal("internal: a64 verify ({}): adr at +{} targets out-of-bounds offset {}", info.name, pc * 4, tb);
        } else if (w == ret()) {
            has_exit = true;
        } else if ((w & 0xFFFFFC1Fu) == 0xD61F0000u) {
            u32 rn = (w >> 5) & 31u;
            if (info.bti && !info.has_inline_asm && (rn == 16 || rn == 17))
                fatal("internal: a64 verify ({}): BTI jump-table br x{} at +{} must not use x16/x17", info.name, rn, pc * 4);
        }

        // SSP markers.
        if (info.ssp) {
            if ((w & 0xFFFFFFE0u) == 0xD53BD040u) has_ssp_load = true; // mrs reg, tpidr_el0
            if (w == 0xCA110210u) has_ssp_eor = true;                  // eor x16, x16, x17
        }

        if (info.has_inline_asm) continue;

        // Track callee-saved register saves/restores against SP or FP, and verify SP writeback alignment.
        if ((w & 0x3A000000u) == 0x28000000u) {
            // LDP / STP family (integer and FP/SIMD).
            u32 opc = w >> 30;
            bool fp = (w >> 26) & 1;
            u32 mode = (w >> 23) & 3;
            bool load = (w >> 22) & 1;
            u32 rn = (w >> 5) & 31;
            u32 rt = w & 31;
            u32 rt2 = (w >> 10) & 31;
            i64 scale = fp ? (i64{4} << opc) : (opc == 2 ? 8 : 4);
            i64 off = a64_sext((w >> 15) & 0x7Fu, 7) * scale;
            if (rn == SP && (mode == 1 || mode == 3) && (off & 15))
                fatal("internal: a64 verify ({}): SP-writeback ldp/stp at +{} misaligns SP by {}", info.name, pc * 4, off);
            if ((rn == SP || rn == FP) && ((!fp && opc == 2) || (fp && opc == 1))) {
                track_stack_save(load, fp, rt);
                track_stack_save(load, fp, rt2);
            }
            if (fp && opc == 2 && load && ((rt >= 8 && rt <= 15) || (rt2 >= 8 && rt2 <= 15)))
                fatal("internal: a64 verify ({}): 128-bit ldp q clobbers callee-saved q8..q15 at +{}", info.name, pc * 4);
        } else if ((w & 0x3B000000u) == 0x39000000u) {
            // LDR / STR unsigned immediate.
            u32 size = w >> 30, opc = (w >> 22) & 3, rn = (w >> 5) & 31, rt = w & 31;
            bool fp = (w >> 26) & 1;
            if (fp && size == 0 && opc == 3 && rt >= 8 && rt <= 15)
                fatal("internal: a64 verify ({}): 128-bit ldr q{} at +{} clobbers upper 64 bits", info.name, rt, pc * 4);
            if (rn == SP || rn == FP) {
                if (!fp && size == 3 && (opc == 0 || opc == 1)) track_stack_save(opc == 1, false, rt);
                if (fp && size == 3 && (opc == 0 || opc == 1)) track_stack_save(opc == 1, true, rt);
            }
        } else if ((w & 0x3B200000u) == 0x38000000u) {
            // LDUR / STUR / pre-index / post-index.
            u32 size = w >> 30, opc = (w >> 22) & 3, rn = (w >> 5) & 31, rt = w & 31;
            u32 idx_mode = (w >> 10) & 3;
            bool fp = (w >> 26) & 1;
            i64 off = a64_sext((w >> 12) & 0x1FFu, 9);
            if (rn == SP && (idx_mode == 1 || idx_mode == 3) && (off & 15))
                fatal("internal: a64 verify ({}): SP-writeback ldr/str at +{} misaligns SP by {}", info.name, pc * 4, off);
            if (fp && size == 0 && opc == 3 && rt >= 8 && rt <= 15)
                fatal("internal: a64 verify ({}): 128-bit ldr q{} at +{} clobbers upper 64 bits", info.name, rt, pc * 4);
            if (rn == SP || rn == FP) {
                if (!fp && size == 3 && (opc == 0 || opc == 1)) track_stack_save(opc == 1, false, rt);
                if (fp && size == 3 && (opc == 0 || opc == 1)) track_stack_save(opc == 1, true, rt);
            }
        } else if ((w & 0x3B200C00u) == 0x38200800u) {
            // LDR / STR register offset.
            u32 size = w >> 30, opc = (w >> 22) & 3, rt = w & 31;
            bool fp = (w >> 26) & 1;
            if (fp && size == 0 && opc == 3 && rt >= 8 && rt <= 15)
                fatal("internal: a64 verify ({}): 128-bit reg-offset ldr q{} at +{} clobbers upper 64 bits", info.name, rt, pc * 4);
        } else if ((w & 0xDF000000u) == 0x4E000000u || (w & 0xDF000000u) == 0x4F000000u) {
            // 128-bit Advanced SIMD vector write (Q=1, bit 28=0). Exclude UMOV/SMOV (which write GPR Rd).
            bool gpr_dest = (w & 0xBFE0EC00u) == 0x0E002C00u;
            u32 rd = w & 31;
            if (!gpr_dest && rd >= 8 && rd <= 15)
                fatal("internal: a64 verify (%s): 128-bit NEON op (0x%08x) writes q%u at +%zu", info.name, w, rd, pc * 4);
        }
    }

    if (info.ssp && has_exit) {
        if (!glibc_bridge && !has_ssp_load)
            fatal("internal: a64 verify ({}): SSP function missing tpidr_el0 canary load", info.name);
        if (!has_ssp_eor || ssp_fail_calls == 0)
            fatal("internal: a64 verify ({}): SSP function missing canary check or __stack_chk_fail call", info.name);
    }
    // Callee-saved save/restore symmetry is checked after CFG fixpoint so shrink-wrapped
    // noreturn error paths (which enter prologue() and end in brk #0) do not false-positive.

    // Check 4: CFG abstract interpretation for SP alignment/balance and PAC-RET sign/auth state.
    if (info.has_inline_asm) return;
    struct State {
        u8 seen = 0;        // 0 = unseen, 1 = visited
        u8 sp_kind = 0;     // 0 = exact sp_delta, 1 = aligned-unknown (e.g. dynamic align or probe loop)
        u8 sp_mod16 = 0;    // SP % 16 relative to SP_entry
        u8 has_fp = 0;      // 1 if FP holds exact fp_delta
        u8 lr_signed = 0;   // 1 if LR currently holds a PAC-signed pointer
        u8 framed_ever = 0; // 1 if SP was modified on this path
        i64 sp_delta = 0;
        i64 fp_delta = 0;
    };
    Vec<State> st(n);
    Vec<usize> work;
    work.reserve(min<usize>(n, 256));

    auto push_edge = [&](usize from_pc, usize to_pc, State s) {
        if (to_pc >= n || is_data[to_pc])
            fatal("internal: a64 verify ({}): control flows from +{} into invalid offset +{}", info.name, from_pc * 4, to_pc * 4);
        State& dst = st[to_pc];
        if (!dst.seen) {
            s.seen = 1;
            dst = s;
            work.push_back(to_pc);
            return;
        }
        if (dst.sp_mod16 != s.sp_mod16)
            fatal("internal: a64 verify ({}): conflicting SP mod-16 alignment at +{} ({} vs {})", info.name, to_pc * 4,
                  dst.sp_mod16, s.sp_mod16);
        if (dst.lr_signed != s.lr_signed)
            fatal("internal: a64 verify ({}): conflicting PAC-RET LR state at +{} ({} vs {})", info.name, to_pc * 4,
                  dst.lr_signed, s.lr_signed);
        bool changed = false;
        if (dst.sp_kind == 0) {
            if (s.sp_kind == 1) {
                dst.sp_kind = 1, changed = true;
            } else if (dst.sp_delta != s.sp_delta) {
                // Allow exact 4096-byte page-probing loops (sp_down) to widen to aligned-unknown;
                // reject any other mismatched SP delta across CFG merges.
                if ((dst.sp_delta - s.sp_delta) % 4096 == 0) dst.sp_kind = 1, changed = true;
                else
                    fatal("internal: a64 verify ({}): conflicting SP delta at +{} ({} vs {})", info.name, to_pc * 4,
                          dst.sp_delta, s.sp_delta);
            }
        }
        if (dst.has_fp && (!s.has_fp || dst.fp_delta != s.fp_delta)) dst.has_fp = 0, changed = true;
        if (s.framed_ever && !dst.framed_ever) dst.framed_ever = 1, changed = true;
        if (changed) work.push_back(to_pc);
    };

    State init;
    init.seen = 1;
    st[0] = init;
    work.push_back(0);

    auto adjust_sp = [&](State& s, i64 delta) {
        if (delta != 0) s.framed_ever = 1;
        s.sp_mod16 = u8((s.sp_mod16 + (delta & 15)) & 15);
        if (s.sp_kind == 0) s.sp_delta += delta;
    };

    auto match_jump_table = [&](usize br_pc) -> const A64JumpTableInfo* {
        if (!info.jt_tables || info.jt_tables->empty()) return nullptr;
        for (usize back : {usize{2}, usize{3}}) {
            if (br_pc < back) continue;
            u32 aw = code[br_pc - back];
            if ((aw & 0x9F000000u) == 0x10000000u && (aw & 31u) == S1) {
                i64 imm = a64_sext(((aw >> 5) & 0x7FFFFu) << 2 | ((aw >> 29) & 3u), 21);
                i64 tb = i64((br_pc - back) * 4) + imm;
                for (const A64JumpTableInfo& jt : *info.jt_tables)
                    if (i64(jt.start) == tb) return &jt;
            }
        }
        return nullptr;
    };

    while (!work.empty()) {
        usize pc = take_back(work);
        State s = st[pc];
        u32 w = code[pc];

        // Update PAC state.
        if (w == paciasp()) {
            if (s.lr_signed)
                fatal("internal: a64 verify ({}): double paciasp at +{}", info.name, pc * 4);
            s.lr_signed = 1;
        } else if (w == autiasp()) {
            if (!s.lr_signed)
                fatal("internal: a64 verify ({}): autiasp without prior paciasp at +{}", info.name, pc * 4);
            s.lr_signed = 0;
        }

        // Update SP / FP state.
        if ((w & 0x7F800000u) == 0x11000000u || (w & 0x7F800000u) == 0x51000000u) {
            bool sf = w >> 31;
            bool sub = (w >> 30) & 1;
            u32 rd = w & 31, rn = (w >> 5) & 31;
            u32 imm = ((w >> 10) & 0xFFFu) << (((w >> 22) & 1) ? 12 : 0);
            if (sf && rd == SP && rn == SP) {
                adjust_sp(s, sub ? -i64(imm) : i64(imm));
            } else if (sf && rd == FP && rn == SP && !sub && imm == 0) {
                if (s.sp_kind == 0) s.has_fp = 1, s.fp_delta = s.sp_delta;
                else s.has_fp = 0;
            } else if (sf && rd == SP && rn == FP && !sub && imm == 0) {
                if (s.has_fp) s.sp_kind = 0, s.sp_delta = s.fp_delta, s.sp_mod16 = u8(s.fp_delta & 15);
                else s.sp_kind = 1, s.sp_mod16 = 0;
            } else if (sf && rd == SP) {
                s.sp_kind = 1, s.sp_mod16 = 0;
            }
        } else if ((w & 0xFFE0001Fu) == 0x8B20001Fu && ((w >> 5) & 31) == SP) {
            s.sp_kind = 1;
        } else if ((w & 0x3A000000u) == 0x28000000u) {
            u32 mode = (w >> 23) & 3, rn = (w >> 5) & 31;
            if (rn == SP && (mode == 1 || mode == 3)) {
                u32 opc = w >> 30;
                bool fp = (w >> 26) & 1;
                i64 scale = fp ? (i64{4} << opc) : (opc == 2 ? 8 : 4);
                adjust_sp(s, a64_sext((w >> 15) & 0x7Fu, 7) * scale);
            }
        } else if ((w & 0x3B200000u) == 0x38000000u) {
            u32 idx_mode = (w >> 10) & 3, rn = (w >> 5) & 31;
            if (rn == SP && (idx_mode == 1 || idx_mode == 3))
                adjust_sp(s, a64_sext((w >> 12) & 0x1FFu, 9));
        }

        // Propagate CFG edges until least fixed point.
        if (w == ret() || (w & 0xFFE0001Fu) == 0xD4200000u) continue;
        if (w >> 26 == 0x05) {
            if (!ext_call[pc]) push_edge(pc, usize(i64(pc) + a64_sext(w & 0x03FFFFFFu, 26)), s);
            continue;
        }
        if (w >> 26 == 0x25 || (w & 0xFFFFFC1Fu) == 0xD63F0000u) {
            if (ext_call[pc] == 2) continue;
            if (pc + 1 < n) push_edge(pc, pc + 1, s);
            continue;
        }
        if ((w & 0xFFFFFC1Fu) == 0xD61F0000u) {
            if (const A64JumpTableInfo* jt = match_jump_table(pc)) {
                for (u32 off : jt->targets) push_edge(pc, off / 4, s);
            } else if (info.jt_tables) {
                for (const A64JumpTableInfo& jt : *info.jt_tables)
                    for (u32 off : jt.targets) push_edge(pc, off / 4, s);
            }
            continue;
        }
        if ((w & 0xFF000010u) == 0x54000000u || (w & 0x7E000000u) == 0x34000000u) {
            push_edge(pc, usize(i64(pc) + a64_sext((w >> 5) & 0x7FFFFu, 19)), s);
            if (pc + 1 < n) push_edge(pc, pc + 1, s);
            continue;
        }
        if ((w & 0x7E000000u) == 0x36000000u) {
            push_edge(pc, usize(i64(pc) + a64_sext((w >> 5) & 0x3FFFu, 14)), s);
            if (pc + 1 < n) push_edge(pc, pc + 1, s);
            continue;
        }
        if (pc + 1 >= n)
            fatal("internal: a64 verify ({}): control falls off end of function at +{}", info.name, pc * 4);
        push_edge(pc, pc + 1, s);
    }

    // Verify SP alignment/balance, callee-saved symmetry, and PAC-RET invariants against the converged fixpoint state.
    bool framed_exit = false;
    for (usize pc = 0; pc < n; ++pc) {
        if (!st[pc].seen || is_data[pc]) continue;
        const State& s = st[pc];
        u32 w = code[pc];
        if (w == autiasp()) {
            if (s.sp_mod16 != 0 || (s.sp_kind == 0 && s.sp_delta != 0))
                fatal("internal: a64 verify ({}): autiasp at +{} with non-entry SP (mod16={}, delta={})", info.name,
                      pc * 4, s.sp_mod16, s.sp_delta);
        } else if (w == ret()) {
            framed_exit |= s.framed_ever != 0;
            if (s.sp_mod16 != 0 || (s.sp_kind == 0 && s.sp_delta != 0))
                fatal("internal: a64 verify ({}): ret at +{} with unbalanced SP (mod16={}, delta={})", info.name,
                      pc * 4, s.sp_mod16, s.sp_delta);
            if (info.pac_ret && s.lr_signed)
                fatal("internal: a64 verify ({}): ret at +{} without autiasp", info.name, pc * 4);
        } else if (w >> 26 == 0x05 && ext_call[pc]) {
            framed_exit |= s.framed_ever != 0;
            if (s.sp_mod16 != 0 || (s.sp_kind == 0 && s.sp_delta != 0))
                fatal("internal: a64 verify ({}): tail call at +{} with unbalanced SP (mod16={}, delta={})",
                      info.name, pc * 4, s.sp_mod16, s.sp_delta);
            if (info.pac_ret && s.lr_signed)
                fatal("internal: a64 verify ({}): tail call at +{} without autiasp", info.name, pc * 4);
        } else if (w >> 26 == 0x25 || (w & 0xFFFFFC1Fu) == 0xD63F0000u) {
            if (s.sp_mod16 != 0)
                fatal("internal: a64 verify ({}): call at +{} with misaligned SP (mod16={})", info.name, pc * 4, s.sp_mod16);
        }
    }
    if ((restored_gpr & ~saved_gpr) || (framed_exit && saved_gpr != restored_gpr))
        fatal("internal: a64 verify (%s): mismatched callee-saved GPR save/restore masks (0x%x vs 0x%x)", info.name,
              saved_gpr, restored_gpr);
    if ((restored_fpr & ~saved_fpr) || (framed_exit && saved_fpr != restored_fpr))
        fatal("internal: a64 verify (%s): mismatched callee-saved FPR save/restore masks (0x%x vs 0x%x)", info.name,
              saved_fpr, restored_fpr);
}
