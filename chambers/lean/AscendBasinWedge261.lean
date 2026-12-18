import AscendBasinHold261

/-! A compact two-parameter search allows both
fixed-coefficient and velocity-shear descent. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open Bautin (model)
variable {p r : Params} {m : Plane}

def depth (p : Params) := p.C/(p.A-1)^4
def footing (p : Params) := min p.e (min (floor p) (cutoff p))

structure Wedge (p r : Params) : Prop where
  index : r.q=p.q
  low : depth p*(r.A-1)^4≤r.C
  high : r.C≤p.C
  bound : r.A≤p.A
  bottom : footing p≤r.e
  joins : JoinedIn U (model p) (model r)
  won : Win r

theorem depth_pos (h : 1<p.A) (hc : 0<p.C) : 0<depth p := div_pos hc (pow_pos (sub_pos.mpr h) 4)
theorem Wedge.same (h : Win p) : Wedge p p := by
  have ha : p.A≠1 := ne_of_gt (by linarith only [h.2.1.large])
  exact ⟨rfl,(div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr ha))).le,le_rfl,le_rfl,
    min_le_left _ _,JoinedIn.refl h.1,h⟩
namespace Wedge
variable (h : Wedge p r) (hc : 0<p.C)
include h
theorem size : 1<p.A := by linarith only [h.won.2.1.large,h.bound]
include hc
theorem floor_C : depth p≤r.C := by
  have hv : 1≤r.A-1 := by linarith only [h.won.2.1.large]
  exact (le_mul_of_one_le_right (depth_pos h.size hc).le (one_le_pow₀ hv)).trans h.low
theorem force : 0<r.C := (depth_pos h.size hc).trans_le (h.floor_C hc)
theorem floor_e : footing p≤floor r ∧ footing p≤cutoff r := by
  have ha := h.won.2.1.pos
  have ht := h.won.2.1.t_pos
  have hv := h.force hc
  constructor
  · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
    have hf : |(1-2*r.q)*r.C|≤|(1-2*p.q)*p.C| := by
      rw [h.index,abs_mul,abs_mul,abs_of_pos hv,abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left h.high (abs_nonneg _)
    unfold floor
    have he := mul_le_mul hf (add_le_add_right h.bound 1) (add_pos zero_lt_one ha).le (abs_nonneg _)
    linarith only [he]
  refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
  have he : r.t=p.t := by rw [Params.t,h.index];rfl
  unfold cutoff
  rw [←h.index,←he,abs_of_pos hc,abs_of_pos hv]
  gcongr
  · exact h.high
  exact h.bound

theorem within {u : Base} (hu : u∈hill r (footing p)) : Wedge p (fit r u) := by
  obtain ⟨hb,hf,hj,hw⟩ := hu
  have hd := depth_pos h.size hc
  have ha : 1<(fit r u).A := by linarith only [hw.1.large]
  refine ⟨h.index,?_,h.high,hb.trans h.bound,hf,h.joins.trans hj,hj.target_mem,hw⟩
  refine (mul_le_mul_of_nonneg_left ?_ hd.le).trans h.low
  exact pow_le_pow_left₀ (sub_nonneg.mpr ha.le) (sub_le_sub_right hb 1) 4

theorem shear {s : ℝ} (hs : 0<s) (ht : s≤1) (hw : Win (Shear.push r s))
    (hj : JoinedIn U (model r) (model (Shear.push r s))) : Wedge p (Shear.push r s) := by
  have ha : 1<r.A := by linarith only [h.won.2.1.large]
  have hp := Shear.A_pos ha hs
  have hu : Shear.A r s≤r.A := by
    unfold Shear.A
    linarith only [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr ha.le)]
  have hn := Shear.N_pos ha hs
  have hN : s≤Shear.N r s := by
    have hz := Shear.E_ge ha hs ht
    unfold Shear.ε at hz
    simpa only [one_mul] using (le_div_iff₀ hs).mp (sub_nonneg.mp hz)
  have hN' : s^2≤s/Shear.N r s := by
    rw [le_div_iff₀ hn]
    have he : s^2*Shear.N r s=s*Shear.A r s/r.A := by
      unfold Shear.N
      field_simp
    rw [he,div_le_iff₀ (zero_lt_one.trans ha)]
    exact mul_le_mul_of_nonneg_left hu hs.le
  have hf := h.force hc
  refine ⟨h.index,?_,?_,hu.trans h.bound,h.bottom.trans (Shear.lower_e h.won.2.1 hf.le hs ht),h.joins.trans hj,hw⟩
  · change depth p*(Shear.A r s-1)^4≤(s/Shear.N r s)^2*r.C
    rw [show depth p*(Shear.A r s-1)^4=(s^2)^2*(depth p*(r.A-1)^4) by unfold Shear.A;ring]
    exact (mul_le_mul_of_nonneg_left h.low (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg s) hN' 2) hf.le)
  refine (mul_le_of_le_one_left hf.le ?_).trans h.high
  exact pow_le_one₀ (div_pos hs hn).le ((div_le_one hn).mpr hN)

end Wedge
end Chambers.Ascend.Basin