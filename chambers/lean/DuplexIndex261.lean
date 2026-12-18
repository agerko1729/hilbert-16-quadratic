import Duplex261

/-! The upper-index one-direction band cannot host two present marks
unless both traces vanish. -/
open Set
noncomputable section
namespace Chambers.Duplex
open Offset (Raw)
variable {m n : Plane} {p : Raw}

open FourCycles in
theorem high_side {c : Params} (h : c.oneDirection) (hq : 1 < c.q)
    (hz : c.field.eval m=0) (hm : 0<m.2) (hh : Tests.Present c.field m) :
    0 ≤ c.α ∧ (c.field.trace m ≠ 0 → 0 < c.β) := by
  have hr := c.saddleRange_of_cases (.inr h)
  rcases hh with ht|⟨G,hG,hc⟩
  · have hb := Tests.data hr hz hm
    refine ⟨?_,fun hh => (hh ht).elim⟩
    rw [hb.2,Params.h] at ht
    have ha : m.2=c.A := sub_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp ht).resolve_right hm.ne')).resolve_right (by linarith))
    simp [Params.α,←ha,hb.1]
  obtain ⟨z,hz,hn,⟨t,ht,hp⟩,rfl⟩ := hG
  let L : Loop c.field := ⟨z,hz,hn,t,ht,hp⟩
  obtain ⟨d⟩ := Saddle.nonempty_twoArcs_of_range hr.1 hr.2.2.2 L hm hc
  have hu := One.high_index c h hq (d.paired hr)
  exact ⟨hu.1.le,fun _ => hu.2⟩

open FourCycles in
theorem not_high {c : Params} (h : c.oneDirection)
    (hz : c.field.eval m=0) (hm : 0<m.2) (hh : Tests.Present c.field m)
    (hz' : c.field.eval n=0) (hn : n.2<0) (hh' : Tests.Present c.field n)
    (ht : c.field.trace m≠0 ∨ c.field.trace n≠0) : c.q < 0 := by
  rcases h.2.1 with hq|hq
  · exact hq
  exfalso
  let u := c.flipConjugacy h.1.ne'
  have he := Tests.flip_trace h.1 n
  obtain ⟨ha,hb⟩ := high_side h hq hz hm hh
  obtain ⟨ha',hb'⟩ := high_side (c.flipped_oneDirection h) hq (u.equilibrium hz')
    (div_pos (neg_pos.mpr hn) h.1) (hh'.map u he)
  rcases ht with ht|ht
  · rw [(c.flipped_residues h.1).1] at ha'
    exact (div_neg_of_neg_of_pos (neg_neg_of_pos (hb ht)) h.1).not_ge ha'
  have hu := hb' (he.trans_ne (mul_ne_zero u.nz ht))
  rw [(c.flipped_residues h.1).2] at hu
  exact hu.not_ge (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) h.1.le)

theorem low (a : Tests.At p.make m) (b : Tests.At p.make n)
    (hm : 0<m.2) (hn : n.2<0) (ht : tr p.make m ≠ 0 ∨ tr p.make n ≠ 0)
    (hi : p.q<0 ∨ 1<p.q) (hg : p.B^2+4*(1-p.q)*p.C < 0) :
    p.q < 0 := by
  obtain ⟨w⟩ := Tests.roots (offset a b hm hn ht)
  have hw : w.params.oneDirection := by
    refine ⟨div_pos w.hr w.hs,hi,?_,?_⟩
    · intro he
      have hh := w.P_ne
      change p.q= -(1/2) at he
      change 1+2*p.q ≠ 0 at hh
      exact hh (by linarith only [he])
    change 1+4*(1-p.q)*(p.C/p.B^2)<0
    have hb : p.B≠0 := w.B_ne
    rw [show 1+4*(1-p.q)*(p.C/p.B^2)=(p.B^2+4*(1-p.q)*p.C)/p.B^2 by field_simp]
    exact div_neg_of_neg_of_pos hg (sq_pos_of_ne_zero hb)
  have he := a.zero
  have hv := b.zero
  have ha := a.showUp
  have hb := b.showUp
  rw [←field_eval,Tests.spec] at he hv
  rw [Tests.spec] at ha hb
  rw [←field_trace,←field_trace,Tests.spec] at ht
  refine not_high hw (w.change.equilibrium he) (Tests.Roots.mot w hm)
    (ha.map w.change (Tests.Roots.scalar w m)) (w.change.equilibrium hv)
    (Tests.Roots.neg w hn) (hb.map w.change (Tests.Roots.scalar w n)) ?_
  rw [Tests.Roots.scalar,Tests.Roots.scalar]
  exact ht.imp (mul_ne_zero w.change.nz) (mul_ne_zero w.change.nz)
end Chambers.Duplex