import AscendMixedTrap261
import AscendFullStack261

/-! At an extremal ordinate of a regular complete motion
the sign of the restoring force is forced. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model)
open Bautin.Sky (g)
variable {p : Params} {z : ℝ → Space} {s : ℝ}

theorem min_gain {y D H : ℝ → ℝ} {r : ℝ} (hH : ∀ t, 0<H t) (hd : ∀ t, HasDerivAt y (H t * D t) t)
    (hy : ∀ t, y 0≤y t) (hr : HasDerivAt D r 0) : D 0=0 ∧ 0≤r := by
  have he : H 0*D 0=0 := (show IsLocalMin y 0 from Eventually.of_forall hy).hasDerivAt_eq_zero (hd 0)
  have h₀ := (mul_eq_zero.mp he).resolve_left (hH 0).ne'
  refine ⟨h₀,?_⟩
  by_contra! hn
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), D t<0 := by
    have h := eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun t => -D t)
      (by rw [hr.fun_neg.deriv];exact neg_pos.mpr hn) (by simp [h₀])
    filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    exact neg_pos.mp (sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr ht'))))
  obtain ⟨δ,hδ,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hu : StrictAntiOn y (Icc 0 δ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun t _ => (hd t).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro t ht
    rw [(hd t).deriv]
    exact mul_neg_of_pos_of_neg (hH _) (he ht)
  exact (hu ⟨le_rfl,hδ.le⟩ ⟨hδ.le,le_rfl⟩ hδ).not_ge (hy δ)

theorem normal_eq (p : Params) (a : Plane) : (vel (model p) a).2=a.1*a.2+g p := by
  simp [vel,hom,model,g];ring

theorem turn_eq {a : Plane} (hy : 0<a.2) (h : (vel (model p) a).2=0) :
    vel (model p) a=(p.R a.2,0) := by
  have he : a.1=p.xNull a.2 := by
    rw [normal_eq] at h
    rw [p.xNull_eq,eq_div_iff hy.ne']
    unfold g at h
    simp only [Params.t,div_eq_mul_inv] at *
    linarith
  rw [←evalu,show a=(p.xNull a.2,a.2) from Prod.ext he rfl,p.field_nullcline hy.ne']

theorem extremal_force (h : Trajectory (model p) z) (hw : ∀ t, 0<(z t).2)
    (hn : vel (model p) (affine (z 0))≠0)
    (hy : 0<(affine (z 0)).2) (hs : s≠0)
    (he : ∀ t, s*(affine (z 0)).2≤s*(affine (z t)).2) :
    0<s*p.R (affine (z 0)).2 := by
  let a := affine ∘ z
  let X (t : ℝ) := (a t).1
  let Y (t : ℝ) := (a t).2
  let F (t : ℝ) := vel (model p) (a t)
  let H (t : ℝ) := (z t).2
  have hx (t : ℝ) : HasDerivAt X (H t*(F t).1) t := (h.affine_rate (hw t).ne').fst
  have hv (t : ℝ) : HasDerivAt Y (H t*(F t).2) t := (h.affine_rate (hw t).ne').snd
  have hu (t) : (F t).2=X t*Y t+g p := normal_eq _ _
  have hl (t) : HasDerivAt (fun i => s*Y i) (H t*(s*(X t*Y t+g p))) t := by
    rw [←hu,mul_left_comm]
    exact (hv t).const_mul s
  have hd := ((((hx 0).fun_mul (hv 0)).add_const (g p)).const_mul s)
  obtain ⟨h₀,hg⟩ := min_gain hw hl he hd
  have ht : (F 0).2=0 := (hu _).trans ((mul_eq_zero.mp h₀).resolve_left hs)
  have h₁ : F 0=(p.R (Y 0),0) := turn_eq hy ht
  rw [h₁] at hg
  have hne : p.R (Y 0)≠0 := by
    intro e
    rw [e] at h₁
    exact hn h₁
  have hb : 0≤s*p.R (Y 0) := by
    apply nonneg_of_mul_nonneg_left _ (show 0<H 0*Y 0 from mul_pos (hw 0) hy)
    dsimp only at hg
    linarith only [hg]
  exact lt_of_le_of_ne hb (mul_ne_zero hs hne).symm

end Chambers.Ascend
