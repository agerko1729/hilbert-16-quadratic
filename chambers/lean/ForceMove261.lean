import Forced261
import AffineCycle261

/-! Transport of robust persistence through affine coordinate changes
    and arbitrary nonzero constant changes of time. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Tests
open Chambers.Affine
open FourCycles (Conjugacy Surrounds)
variable {f g : Coeff} {m v : Plane} {M : Matrix2} {u : Plane} {r : ℝ}

theorem Touches.move (h : Touches f m v) (X : Plane ≃ₜ Plane)
    (Q : Coeff → Coeff) (hq : Tendsto Q (𝓝 g) (𝓝 f))
    (hc : ∀ k, ∃ b : Conjugacy (field k) (field (Q k)), b.map=X.symm) :
    Touches g (X m) (X v) := by
  intro W hW
  filter_upwards [hq.eventually (h _ (X.continuous.continuousAt.preimage_mem_nhds hW))]
    with k hk he
  obtain ⟨b,hb⟩ := hc k
  rw [←field_eval] at he
  have he' := b.equilibrium he
  rw [field_eval,hb,X.symm_apply_apply] at he'
  obtain ⟨G,hG,hs,y,hy,hy'⟩ := hk he'
  have hb' : b.symm.map=X := by change b.map.symm=X;rw [hb];rfl
  have hz := b.symm.periodic hG
  rw [hb'] at hz
  exact ⟨_,hz,Conjugacy.surrounds_map X hs, X y,mem_image_of_mem X hy,hy'⟩

theorem Robust.move (h : Robust f m) (b : Conjugacy (field f) (field g))
    (ht : ∀ v, Touches f m v → Touches g (b.map m) (b.map v)) : Robust g (b.map m) := by
  intro G hG hs hu v hv
  let H := b.map.symm '' G
  have hp : (field f).PeriodicOrbit H := b.symm.periodic hG
  have hS : Surrounds H m := by
    simpa only [Homeomorph.symm_apply_apply] using Conjugacy.surrounds_map b.map.symm hs
  have huniq (K) (hK : (field f).PeriodicOrbit K) (hk : Surrounds K m) : H=K := by
    unfold H
    rw [hu _ (b.periodic hK) (Conjugacy.surrounds_map b.map hk),image_image]
    simp
  have hx := ht _ (h H hp hS huniq _ (mem_image_of_mem _ hv))
  rwa [Homeomorph.apply_symm_apply] at hx

theorem Robust.push (h : Robust f m) (b : Pushes M u f g) : Robust g (act M m+u) := by
  apply h.move b.conjugacy
  intro v hv
  let Q := change (inv M) (-act (inv M) u)
  have hm := b.inverse.nonsingular
  have he : Q g=f := (change_spec _ _ g hm).unique b.inverse
  have c : Continuous Q := change_cont continuous_const continuous_const continuous_id (fun _ => hm)
  have hq : Tendsto Q (𝓝 g) (𝓝 f) := he ▸ c.tendsto g
  apply hv.move b.conjugacy.map Q hq
  intro k
  refine ⟨(change_spec _ _ k hm).conjugacy,?_⟩
  apply Homeomorph.ext
  intro p
  change act (inv M) p+ -act (inv M) u=act (inv M) (p-u)
  rw [act_sub,sub_eq_add_neg]

theorem Robust.scale (h : Robust f m) (hr : r ≠ 0) : Robust (r • f) m := by
  apply h.move (clockChange f r hr)
  intro v hv
  let Q : Coeff → Coeff := fun k => r⁻¹ • k
  have he : Q (r • f)=f := inv_smul_smul₀ hr _
  have c : Continuous Q := by unfold Q;fun_prop
  exact hv.move (Homeomorph.refl _) Q (by simpa only [he] using c.tendsto (r • f))
    (fun k => ⟨clockChange k _ (inv_ne_zero hr),rfl⟩)

end Chambers.Tests
