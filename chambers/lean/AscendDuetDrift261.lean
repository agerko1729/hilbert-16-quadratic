import AscendDuetBoard261

/-! A wall with nonnegative forcing excludes every
    nonrepelling return around the outermost positive equilibrium. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Duets
open FourCycles Confinement
open Bautin (model)
open Bautin.Sky
open Bautin.Sky.Press (north)
variable {p : Params} {m : Plane} {s : ℝ} (w : LargerSide p)

theorem falls {f D : ℝ → ℝ} (hf : ∀ t,HasDerivAt f (D t) t) (hd : ∀t,0<f t → D t<0)
    {x y : ℝ} (hxy : x<y) (hy : 0<f y) : f y<f x := by
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun t => f y-f t)
    (by rw [((hf y).const_sub _).deriv];exact neg_pos.mpr (hd y hy)) (sub_self _)
  obtain ⟨t,ht,hv⟩ := ((show ∀ᶠ t in 𝓝[<] y,t∈Ioo x y from Ioo_mem_nhdsLT hxy).and
    (ht.filter_mono nhdsWithin_le_nhds)).exists
  have hi : f y<f t := sub_neg.mp (sign_eq_neg_one_iff.mp (hv.trans (sign_neg (sub_neg.mpr ht.2))))
  obtain ⟨b,hb,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hxy.le)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
  have he := hi.trans_le (hm (Ioo_subset_Icc_self ht))
  rcases hb.1.eq_or_lt with rfl|hb₀
  · exact he
  have hb₁ := hb.2.lt_of_ne (fun h => he.ne' (congrArg f h))
  have hv : IsLocalMax f b := Filter.mem_of_superset (Icc_mem_nhds hb₀ hb₁) hm
  exact ((hd b (hy.trans he)).ne (hv.hasDerivAt_eq_zero (hf b))).elim

include w in
theorem board_exponent (L : Loop p.field) (hy : ∀t,0<(L.z t).2)
    (hs : 0<gain p s) (hf : ∀y,0<y → 0≤res p s y) {a : ℝ} (ha : 0<board p s (L.z a)) :
    0<divergenceIntegral L := by
  have hq := w.left
  have hp : 0<share p := by unfold share;positivity
  let tr : ℝ → ℝ := fun t => p.field.trace (L.z t)
  have hc : Continuous tr := by
    have := L.continuous
    unfold tr Field.trace Poly.dx Poly.dy
    fun_prop
  let W t := Real.exp (-share p * ∫x in a..t,tr x)
  have hd (t) : HasDerivAt W (W t * (-share p*tr t)) t :=
    ((intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_mul (-share p)).exp
  let F t := W t*board p s (L.z t)
  let D t := -W t*(L.z t).2*(gain p s*board p s (L.z t)+res p s (L.z t).2)
  have hw (t) : 0<W t := Real.exp_pos _
  have hk (t) : HasDerivAt F (D t) t := by
    apply ((hd t).mul (board_deriv w s L t)).congr_deriv
    unfold D tr;ring
  have hv (t) (ht : 0<F t) : D t<0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos (hw t)) (hy t))
      (add_pos_of_pos_of_nonneg (mul_pos hs (pos_of_mul_pos_right ht (hw t).le)) (hf _ (hy t)))
  have he : F (a+L.T)=W (a+L.T)*board p s (L.z a) := by unfold F;rw [L.per]
  have hh := falls hk hv (lt_add_of_pos_right a L.pos) (he.symm ▸ mul_pos (hw _) ha)
  rw [he] at hh
  have hm := (mul_lt_mul_iff_left₀ ha).mp hh
  have hper : Function.Periodic tr L.T := fun t => congrArg p.field.trace (L.per t)
  have hu := hper.intervalIntegral_add_eq 0 a
  simp only [zero_add] at hu
  unfold W at hm
  rw [Real.exp_lt_exp,intervalIntegral.integral_same,mul_zero,←hu] at hm
  exact pos_of_mul_neg_right hm (neg_nonpos.mpr hp.le)

include w in
theorem board_excludes {G : Orbit} {P : ℝ → ℝ} {r : ℝ}
    (hG : G⊆upperHalfPlane) (hm : Surrounds G m) (hr : ReturnAt p.field G P r)
    (hy : 0<m.2) (he : p.field.eval m=0) (ht : ∀ y,m.2<y → p.R y<0)
    (hs : 0<gain p s) (hf : ∀y,0<y → 0≤res p s y) : 1<deriv P r := by
  have hq := w.left
  have hs' : 0<s := pos_of_mul_pos_right ((div_pos hq (by positivity)).trans
    (sub_pos.mp hs)) (sub_nonneg.mpr w.right.le)
  have ha := board_mark w hy he hs' ht hf
  obtain ⟨a,h₀,_,h₁⟩ := launches hr.periodic hm
  obtain ⟨L,e,_,hh⟩ := ChamberFlightConvergence.return_loop hr
  obtain ⟨t,hb⟩ : launch m (a false)∈range L.z := e.symm ▸ h₁ false
  have hv : 0<board p s (L.z t) := by
    rw [hb,show board p s (launch m (a false))=board p s m-a false*m.2 by simp [board,launch];ring]
    exact sub_pos.mpr ((mul_neg_of_neg_of_pos h₀ hy).trans_le ha)
  rw [hh,←Real.exp_zero,Real.exp_lt_exp]
  exact board_exponent w L (fun t => hG (e ▸ mem_range_self t)) hs hf hv

end Chambers.Ascend.Duets
