import AscendFullStack261
import AscendMixedWell261

/-! Uniqueness of the opposite equilibrium throughout
the closed mixed-profile estimates. -/
open Set
noncomputable section
namespace Chambers.Ascend
open FourCycles Confinement
open One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Pure)
variable {p : Params} {m z : Plane} {b : Positive.Profile}

theorem LargerSide.mirror (h : LargerSide p) : LargerSide p.flipped :=
  ⟨one_div_pos.mpr h.pos,h.left,h.right,h.contrast,h.theta⟩

theorem LargerSide.pure_back (w : LargerSide p) (hp : Pure (model p)) : Pure (model p.flipped) :=
  Pure.pull (Bautin.Sky.exchange_push w.hp).inverse (hp.scale (by simp [w.pos.ne']))

theorem LargerSide.finite_fixed (w : LargerSide p) (hp : Pure (model p)) : (Limit.fixed (model p)).Finite :=
  Limit.simple_finite_fixed (fun a ha => (hp a ha).ne') w.infinity

theorem FullBox.upper_well (h : FullBox p b) (w : LargerSide p) (hh : Short p)
    (hm : p.field.eval m=0) (hy : p.A≤m.2) : Well p m := by
  refine ⟨w,w.pos.trans_le hy,hm,(h.cap_zero w hh.soft hm hy).2,?_⟩
  intro a ha he
  exact (h.split_zero w hh hm hy he).resolve_left ha.not_gt

theorem FullBox.lower_well (h : FullBox p b) (w : LargerSide p) (hh : Short p)
    (hm : p.flipped.field.eval m=0) (hy : 0<m.2) : Well p.flipped m := by
  have hw := w.mirror
  have hu := w.pure_back (h.pure w hh)
  have hp : 0<p.flipped.field.det m := by
    rw [determinant]
    exact hu m ((evalu _ _).symm.trans hm)
  refine ⟨hw,hy,hm,hp,?_⟩
  intro a ha hz
  have he {s : Plane} (hs : 0<s.2) (he : p.flipped.field.eval s=0) :
      -p.A*s.2≤ -1 ∧ p.R (-p.A*s.2)=0 := by
    have hv := (axis_zero hw he).2.2.1
    rw [p.flipped_R w.pos.ne',div_eq_zero_iff] at hv
    have hR := hv.resolve_right (pow_ne_zero _ w.pos.ne')
    have hr : -p.A*s.2<0 := mul_neg_of_neg_of_pos (neg_neg_of_pos w.pos) hs
    exact ⟨le_of_not_gt (fun e => (h.opposite ⟨e.le,hr⟩).ne' hR),hR⟩
  obtain ⟨h₁,h₂⟩ := he ha hz
  obtain ⟨h₃,h₄⟩ := he hy hm
  have hd := (h.lower_anti w).injOn h₁ h₃ (by simp only [h₂,h₄,zero_div])
  have hs := mul_left_cancel₀ (neg_ne_zero.mpr w.pos.ne') hd
  exact Prod.ext (by rw [(axis_zero hw hm).2.1,(axis_zero hw hz).2.1,hs]) hs

def Descends (p : Params) (m : Plane) := ∃ x, Cross p m x ∧
  ∀ y, x≤y → Cross p m y → deriv (Confinement.delta p.field m) y<0

theorem Stack.descends (s : Stack p m) (w : LargerSide p) (hb : 0≤p.β) : Descends p m := by
  refine ⟨s.r,s.high,?_⟩
  intro y hy h
  rcases s.all ⟨h.ray,sub_eq_zero.mpr h.fix⟩ with he|he|rfl
  · exact ((s.lc.trans s.cr).not_ge (he ▸ hy)).elim
  · exact (s.cr.not_ge (he ▸ hy)).elim
  exact (s.larger_slopes w hb).2.2

theorem crossed {G : Orbit} (he : p.field.eval m=0) (hy : 0<m.2)
    (hG : p.field.PeriodicOrbit G) (hs : Surrounds G m) : ∃ x, Cross p m x := by
  obtain ⟨x,_,hx,ht⟩ := launches hG hs
  exact ⟨x true,he,hy,disk_return hG hs he (horiz p) hx (ht true) _ ⟨hx,le_rfl⟩,
    periodic_fixed hG hs he (horiz p) hx (ht true)⟩

theorem FullBox.back_descends (h : FullBox p b) (hm : m∈p.flipped.field.marks) (hy : 0<m.2) :
    Descends p.flipped m := by
  obtain ⟨G,hG⟩ := hm
  obtain ⟨x,hx⟩ := crossed hG.2.1 hy hG.1.1 hG.2.2
  refine ⟨x,hx,?_⟩
  intro y _ he
  by_contra! hn
  obtain ⟨G,P,r,hg,_,hr,hd⟩ := middle he hn
  exact (h.strict hg hr).not_ge hd

end Chambers.Ascend
