import SctCutForm261

/-! Strict one-way crossings provide a uniform lower
    bound for the denominator on any relevant guard. -/
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Sct.Cut
open Wheel
open Angle (along)
open Dulac (V)
variable {P : Base} {e : ℝ} {w : Plane} {K : Set Plane}

def Admissible (P : Base) (u : Plane) := ∀ p : Plane,p≠0 → 0<R P u p
def Cert (P : Base) (e : ℝ) (w : Plane) := 1<e ∧ Admissible P (v P e w) ∧ ∀ p,R P w p≤0

theorem contV : Continuous (fun x : Plane×Plane=>V x.1 x.2) := by unfold V along;fun_prop
theorem contv : Continuous (fun P=>v P e w) := by unfold v Base.mass Base.a Base.b Base.d;fun_prop
theorem contR : Continuous (fun x : (Base×Plane)×Plane=>R x.1.1 x.1.2 x.2) := by
  have := Base.contW
  unfold R hom along Affine.perp;fun_prop

theorem repr {p : Plane} (hp : p≠0) : ∃ u∈Metric.sphere (0:Plane) 1, ‖p‖ • u=p := by
  have hz := norm_ne_zero_iff.mpr hp
  refine ⟨‖p‖⁻¹ • p, ?_,?_⟩
  · simp [norm_smul,hz]
  rw [smul_smul,mul_inv_cancel₀ hz,one_smul]

theorem sphere_ne {p : Plane} (hp : p∈Metric.sphere (0:Plane) 1) : p≠0 := by
  rintro rfl;simp at hp

theorem openAdmissible : IsOpen {z : Base×Plane | Admissible z.1 z.2} := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  have hh : ∀ᶠ x in 𝓝 z, ∀ p∈Metric.sphere (0:Plane) 1,0<R x.1 x.2 p := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro p hp; exact (isOpen_lt continuous_const contR).eventually_mem (hz _ (sphere_ne hp))
  filter_upwards [hh] with x hx p hp
  obtain ⟨u,hu,he⟩:=repr hp
  rw [←he,homogeneous]
  exact mul_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp)) (hx u hu)

theorem Admissible.side (h : Admissible P w) (hk : Guard P.W K) : ∀ p∈closure (inner K),0<V w p := by
  obtain ⟨u,hu,he⟩:=Dulac.Certificate.perp w
  apply hk.divisor (V w) ((smoothV w).differentiable one_ne_zero) (e:= -1) (by norm_num) _ hu
  · intro t _
    have hz : along w (t • u)=0 := by simp [along] at *;linear_combination t*he
    simp [V,hz]
  intro p hp
  rw [neg_one_mul,neg_neg_iff_pos,derivV,residual,hp,mul_zero,zero_add]
  exact h p (fun he=>by simp [he,V,along] at hp)

theorem Cert.margin (h : Cert P e w) : ∃ δ>0,∀ᶠ Q in 𝓝 P,∀ K,Guard Q.W K →
    ∀ p∈closure (inner K),δ≤V (v Q e w) p := by
  have hs : Continuous (fun s : ℝ=>(P,s • v P e w)) := by fun_prop
  have hx : Admissible P ((1:ℝ) • v P e w) := by rw [one_smul];exact h.2.1
  obtain ⟨s,hs₁,hs₂⟩ := ((eventually_mem_nhdsWithin (s:=Ioi (1:ℝ))).and
    (((hs.tendsto 1).eventually (openAdmissible.eventually_mem hx)).filter_mono nhdsWithin_le_nhds)).exists
  change 1<s at hs₁
  have ht : Continuous (fun Q=>(Q,s • v Q e w)) := continuous_id.prodMk ((continuous_const (y:=s)).smul (contv (e:=e) (w:=w)))
  refine ⟨(s-1)/s,div_pos (sub_pos.mpr hs₁) (zero_lt_one.trans hs₁),?_⟩
  filter_upwards [(ht.tendsto P).eventually (openAdmissible.eventually_mem hs₂)] with Q hh K hk p hp
  have he:=Admissible.side hh hk p hp
  apply (div_le_iff₀ (zero_lt_one.trans hs₁)).mpr
  simp [V,along] at he ⊢
  linarith only [he]

end Chambers.Sct.Cut