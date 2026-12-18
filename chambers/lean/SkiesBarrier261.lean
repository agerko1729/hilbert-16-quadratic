import SkiesWidth261

/-! Close to the invariant line a transverse cut is available
between the finite saddle and the western mark. This cut
works even at a repeated eigenvalue of the limiting node. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Trine.Data.Roots
open Chambers.Affine Wheel Skies
variable {w : Data} (h : w.Roots) {N : Network w.f} {x : Plane}
include h

theorem small_one (ht : w.Small) : w.C<(w.A-w.B)/4 ∧ w.v<(w.A-w.B)/4 ∧
    w.Elimit < w.k*(w.A-w.B)^2/16 := by
  let g := (w.A-w.B)^2/(100*w.A)
  have hg : 0<g := div_pos (sq_pos_of_pos (sub_pos.mpr h.hA)) (mul_pos (by norm_num) h.posA)
  have hc := ht.1.trans_le (min_le_right w.B g)
  have hv := ht.2.trans_le (min_le_right w.B g)
  have he : 100*w.A*g=(w.A-w.B)^2 := by unfold g;field_simp [h.posA.ne']
  have ha : g<(w.A-w.B)/4 := by
    apply lt_of_mul_lt_mul_left _ h.posA.le
    linarith only [he,mul_pos h.posA (sub_pos.mpr h.hA),mul_pos h.posB (sub_pos.mpr h.hA)]
  refine ⟨hc.trans ha,hv.trans ha,?_⟩
  have h₁ : w.v<w.A := by linarith only [hv,ha,h.posA,h.posB]
  have h₂ : w.v^2≤w.A*g := by rw [pow_two];exact mul_le_mul h₁.le hv.le h.v.le h.posA.le
  have h₃ := mul_le_mul h.hA.le hc.le h.hC.le h.posA.le
  have h₄ := mul_le_mul h.hA.le hv.le h.v.le h.posA.le
  have h₅ := mul_le_mul (h.hB.trans h.hA).le hv.le h.v.le h.posA.le
  unfold Elimit
  linarith only [congrArg (fun z=>w.k*z) he,mul_pos h.posK (sq_pos_of_pos (sub_pos.mpr h.hA)),
    mul_le_mul_of_nonneg_left h₂ h.posK.le,mul_le_mul_of_nonneg_left h₃ h.posK.le,
    mul_le_mul_of_nonneg_left h₄ h.posK.le,mul_le_mul_of_nonneg_left h₅ h.posK.le,
    mul_pos (sub_pos.mpr h.k) (sq_pos_of_pos h.v)]

theorem small_d (ht : w.Small) (he : w.Right) : w.d<0 := by
  have hx := (h.right_needs he).2
  rw [w.Etrace] at hx
  rw [w.Wtrace]
  unfold Wlimit
  linarith only [hx,(h.small_one ht).2.2,mul_pos h.posK (sq_pos_of_pos (sub_pos.mpr h.hA)),
    mul_pos (mul_pos h.posK (sub_pos.mpr h.hA)) (sub_pos.mpr h.hB),sq_pos_of_pos h.posA]

theorem small_cut (ht : w.Small) (he : w.Right) (hy : 0<x.2) (hx : x.1= -(w.A+w.B)/2) :
    (vel w.f x).1<0 := by
  obtain ⟨hc,hv,hp⟩ := h.small_one ht
  let g := (w.A-w.B)/4
  have hg : 0<g := by unfold g;linarith only [h.hA]
  have hl : g≤w.bridgeLine x := by
    unfold g bridgeLine;linarith only [hx,hv,mul_pos (mul_pos h.posA h.v) hy]
  have hu : g≤ -w.splitLine x := by
    unfold g splitLine;linarith only [hx,hc,mul_pos (mul_pos h.posB h.hC) hy]
  have hh := mul_le_mul_of_nonneg_left (mul_le_mul hl hu hg.le (hg.le.trans hl)) h.posK.le
  have hs : driftQ x≤1 := by
    have ha : x.1<0 := by linarith only [hx,h.posA,h.posB]
    unfold driftQ;linarith only [mul_neg_of_neg_of_pos ha hy]
  obtain ⟨ha,hb⟩ := h.right_needs he
  have hz : 0<w.excess := add_pos ha (mul_pos h.posB h.hC)
  rw [w.Etrace] at hb
  rw [h.move]
  unfold g at hh
  linarith only [hb,hp,hh,mul_le_mul_of_nonneg_left hs hz.le]

theorem small_no_net (ht : w.Small) (he : w.Right) (hc : N.Pivot w.p) : False := by
  have hi := h.finite_net hc
  let a := -(w.A+w.B)/2
  have ha : a<w.s.1 := by rw [w.seat];unfold a;linarith only [h.hA]
  have hn (q : Space) (hq : q∈N.support) : a<(affine q).1 := by
    rcases hq with hq|⟨p,b,z,hr,t,rfl⟩
    · rw [h.knot_id hq (hi _ (N.knot_mem hq))];exact ha
    let F := fun u=>a-(affine (z u)).1
    have hd (u : ℝ) : HasDerivAt F (-((z u).2*(vel w.f (affine (z u))).1)) u := by
      have hh : HasDerivAt (fun u=>(affine (z u)).1) ((z u).2*(vel w.f (affine (z u))).1) u :=
        (hr.orbit.affine_rate (hi _ (N.track_mem hr u)).ne').fst
      exact hh.const_sub _
    have hf : Continuous F := continuous_iff_continuousAt.mpr fun u=>(hd u).continuousAt
    have h₁ (u : ℝ) (hz : F u=0) : 0<deriv F u := by
      rw [(hd u).deriv]
      exact neg_pos.mpr (mul_neg_of_pos_of_neg (hi _ (N.track_mem hr u))
        (h.small_cut ht he (h.finite_arc hc hr u).1 (sub_eq_zero.mp hz).symm))
    have hm := hi _ (N.knot_mem hr.right)
    have hb : ContinuousAt affine b := by unfold affine;fun_prop (disch := exact hm.ne')
    have hl : Tendsto (affine ∘ z) atTop (𝓝 w.s) := (h.knot_id hr.right hm) ▸ hb.tendsto.comp hr.stop
    obtain ⟨u,hu,hu'⟩ := (((continuous_fst.tendsto _).comp hl).eventually (lt_mem_nhds ha) |>.and (eventually_gt_atTop t)).exists
    by_contra! hg
    have hj : 0<a-(affine (z u)).1 := Ribbon.rise (u:=F) hf h₁ hu' (sub_nonneg.mpr hg)
    exact (sub_pos.mp hj).not_gt hu
  apply hc.uncut (0,1)
  right
  intro q hq
  rw [Network.finite_line _ _ (hi _ hq).ne']
  apply mul_neg_of_pos_of_neg (hi _ hq)
  have hg := hn q hq
  simp only [wedge,Prod.fst_sub,zero_mul,one_mul,zero_sub,neg_lt_zero]
  change 0<(affine q).1- -w.A
  unfold a at hg;linarith only [hg,h.hA]

theorem small_wall (ht : w.Small) (he : w.Right) : w.target∈TraceWall.locus (-1) 1 :=
  h.east_safe he (h.small_d ht he).le (fun _=>h.small_no_net ht he)

end Chambers.Trine.Data.Roots