import AscendValeGlobal261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin.Vale
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Motion
variable {p : Params} {m : Plane} {s r : ℝ}

open Chambers.Affine
open Bautin.Sky (Pure)
section
open FourCycles.Focus.General (R K mode Quad slice phase multiplier D4_slice D6_slice D8_slice)
open Focused (u v a b strength)
theorem septic_weak (h : Mark p) (hz : Hopf.first (model p) (vertex p)=0)
    (hs : strength p=5) (he : SimpleZeros (model p)) :
    (-(model p),vertex p)∈Bautin.Weak := by
  have ho := h.oscillator.trans (h.sliced hz)
  rw [hs] at ho
  have hn : mode (field (-(model p))) (vertex p)=slice (-(a p)) (b p) (-(u p)) (v p) 5 := by
    rw [flip_mode,model_field,ho,flip_slice]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,Node.neg_infinity h.toArea.infinity,?_⟩
  · simp only [Node.neg_vel,neg_eq_zero];rw [←field_eval,model_field];exact h.zero
  · simp only [negate_trace,neg_eq_zero];exact (trace ..).symm.trans h.weak
  · rw [Node.neg_det,←field_det,model_field];exact h.positive
  · rw [flip_jac];exact neg_neg_of_pos (ascending _ _ h.toArea.pos)
  · rw [Hopf.first,hn,D4_slice,mul_zero]
  · rw [Hopf.second,hn,D6_slice];ring
  · have hh := (h.third hz hs).2
    have key : Hopf.third (-(model p)) (vertex p)= -Hopf.third (model p) (vertex p) := by
      rw [Hopf.third,hn,Hopf.third,model_field,ho,D8_slice,D8_slice]
      unfold phase multiplier
      ring
    rw [key];exact neg_neg_of_pos hh
  · intro z hh
    rw [Node.neg_vel,neg_eq_zero] at hh
    rw [Node.neg_det];exact he z hh

end

theorem septic_mismatch (h : Mark p) (hs : Septic p) : Bautin.Sky.Mismatch p := by
  have ht : p.k≠2/3 := by unfold Params.k;linarith only [h.high]
  have hp : p.p=p.pStar := by
    have he := hs.2
    unfold Focused.strength at he
    unfold Params.p Params.pStar Params.k
    rw [div_eq_iff (add_pos zero_lt_one h.toArea.pos).ne']
    linarith only [he]
  have hb := (h.theta.trans h.toArea.back).ne'
  have hg : p.θ=p.β*p.f p.p := by
    rw [←h.rel hs.1];field_simp
  exact fun _ _ hl hr hv he hw => Bautin.Comparison.mismatch p h.range h.k_pos ht hp h.pole hb hg hl hr hv he hw

open Bautin in
theorem weak_pure {z : Bautin.Mark} (hz : z∈Weak) (hh : circuit z.1) : Pure z.1 := by
  have hi := (data_chart hz).1.1.1
  have hv : BautinBands.T (data z).1.1 (data z).1.2<0 := by
    rcases mul_pos_iff.mp hi with he|he
    · exact ((positive_clean hz he.2).nocircuit hh).elim
    exact he.2
  obtain ⟨hd,he⟩ := data_chart hz
  generalize data z = y at hd he hv
  rcases y with ⟨a,x,r,k,w,p⟩
  rw [←he]
  obtain ⟨ha,hx,_,hk,hw,_⟩ := hd
  change x ≠ 0 at hx
  change k < 0 at hk
  change 0 < w at hw
  have hs := build_spec (p:=p) (r:=r) (w:=w) (C:=Bautin.mode a x) hk.ne
  have hm := normal_push a hx hw.ne'
  exact Pure.pull hs.inverse (Pure.pull hm ((Sky.pure_canonical hv).scale hw.ne'))

theorem septic_clear (h : Mark p) (hs : Septic p) (hi : SimpleZeros (model p)) : Clear p := by
  refine ⟨hi,fun he => ?_⟩
  have ht := weak_pure (septic_weak h hs.1 hs.2 hi) (by simpa using reverse_circuit he)
  have hg : Pure (model p) := by simpa using ht.scale (show (-1:ℝ)≠0 by norm_num)
  obtain ⟨N⟩ := network_of_circuit he
  rcases lt_or_ge p.C 0 with hc|hc
  swap
  · obtain ⟨z,hz⟩ := N.inhabit
    exact (h.toArea.interior hc N z (N.knot_mem hz)).ne' (hg.boundary (N.isSaddle hz))
  have hq := h.ne.lt_or_gt.resolve_left fun hq => hc.not_ge (h.toArea.negative_C hq).le
  have hu := only_up h.toArea hq hc
  obtain ⟨u⟩ := hu.flight (west_only hu h.range h.theta.ne'
    (south h.toArea.pos hq h.right h.theta h.alpha (h.top hc)) hg N)
  exact u.impossible h.range h.theta.ne' (septic_mismatch h hs)

end Chambers.Ascend.Basin.Vale
