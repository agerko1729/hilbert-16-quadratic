import HoldControl261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold
open Chambers.Affine
open Rich (R X D Box)
open Glide (K)
variable {P:Base} {r:ℝ}
theorem away (h:Box P r) : r*X P<0 := by
  have hc:=h.amplitude
  rw [Rich.pressure_eq,←Rich.X_eq P h.time.ne'] at hc
  apply neg_of_mul_neg_right _ h.time.le
  linarith only [hc,h.time]
theorem valley (ha:0<P.a) : 4*P.a*R P (center P)= -D P := by
  unfold center R D;field_simp;ring
theorem distinct (h:Box P r) : X P≠center P ∧ X P≠r ∧ r≠center P := by
  have hv:R P (center P)<0:=neg_of_mul_neg_right ((valley h.pos).symm ▸ neg_neg_of_pos h.disc) (by linarith only [h.pos])
  have hg : 0<R P r:=by rw [Rich.R_axis h.root];exact mul_pos (by positivity) h.width
  exact ⟨fun e=>hv.not_gt (e ▸ h.ticks),fun e=>by have hh:=away h;rw [e] at hh;exact hh.not_ge (mul_self_nonneg _),
         fun e=>hv.not_gt (e ▸ hg)⟩
theorem both (h:Box P r) : 0<weight P r ∧ weight P r<1 :=by
  have he:=sq_pos_of_pos h.width
  exact ⟨div_pos he (add_pos he h.disc),(div_lt_one (add_pos he h.disc)).mpr (lt_add_of_pos_right _ h.disc)⟩
theorem pass (h:Box P r) : Pass P (steer P r) r := by
  obtain ⟨hl,hu,_⟩:=distinct h
  obtain ⟨ha,hb⟩:=both h
  have hp:0<strength P r:=div_pos h.ticks (sq_pos_of_ne_zero (sub_ne_zero.mpr hu))
  have hq:0<strength P (center P):=div_pos h.ticks (sq_pos_of_ne_zero (sub_ne_zero.mpr hl))
  have hn:=sub_pos.mpr hb
  constructor
  · intro p;rw [steer,mix,square _ _ h.time.ne' hl,square _ _ h.time.ne' hu];positivity
  intro p he
  rw [steer,mix,square _ _ h.time.ne' hl,square _ _ h.time.ne' hu];positivity
theorem speed (h:Box P r) :
    R P (X P)≤(1+(X P)^2)*gain P (steer P r) :=by
  obtain ⟨hl,hu,_⟩:=distinct h
  obtain ⟨ha,hb⟩:=both h
  have hx:=mul_le_mul_of_nonneg_left (progress _ _ h.time.ne' hl h.ticks) ha.le
  have hy:=mul_le_mul_of_nonneg_left (progress _ _ h.time.ne' hu h.ticks) (sub_nonneg.mpr hb.le)
  rw [steer,blend];linarith only [hx,hy]
theorem move (h:Box P r) (he:¬Cut.FreeWall P) {L:ℝ→Base} (h₀:L 0=P)
    (hd:HasDerivAt L (E (steer P r)) 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), ¬Cut.FreeWall (L t) := by
  apply not_frequently.mp
  intro hf
  exact he ⟨h.clean (excludes h.time h.localRim (pass h) h₀ hd hf),h.merit⟩
end Chambers.Sct.Hold