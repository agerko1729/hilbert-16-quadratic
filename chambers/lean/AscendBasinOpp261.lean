import AscendBasinFirm261

/-! Any collision in a limiting chart is on the open
passive strip, between ordinate minus one and the pole. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles
open FourCycles.Confinement (slope c₁ c₂)
variable {p : Params} {m : Plane} {v w : ℝ}

theorem Area.start (h : Area p) : slope p (-1)<0 := by
  have he : slope p (-1)= -p.α-p.β-(1+p.A)*p.θ+(1+p.A)*p.t^2/p.k*Shelf.room p p.A := by
    have hk := h.k_pos.ne'
    have hb := h.bank.ne'
    unfold Confinement.slope
    rw [p.interpolate_e h.pos hb]
    unfold c₁ c₂ Params.θ Params.t Shelf.room
    generalize he : 1+2*p.q=t at hb ⊢
    field_simp
    unfold Params.k
    rw [←he];ring
  rw [he]
  have ha := add_pos zero_lt_one h.pos
  have hv := div_pos (mul_pos ha (sq_pos_of_pos h.t_pos)) h.k_pos
  linarith only [h.alpha,h.back,h.theta,mul_pos ha h.theta,mul_neg_of_pos_of_neg hv h.room]

theorem Area.push_pole (h : Area p) : 2*c₂ p<c₁ p := by
  have ht := h.bank.ne'
  have he : c₁ p-2*c₂ p=p.A*p.t^2*(p.A-1-2*p.q) := by
    unfold c₁ c₂ Params.t
    field_simp;ring
  rw [←sub_pos,he]
  exact mul_pos (mul_pos h.pos (sq_pos_of_pos h.t_pos)) (by linarith only [h.high,h.large])

theorem Area.left_slope (h : Area p) (hc : 0≤p.C) (hv : 1≤v) : slope p (-v)<0 := by
  have hh := mul_nonneg hc h.pos.le
  have he : p.e<0 := by linarith only [h.force_end,hh]
  have hm := lt_of_lt_of_le zero_lt_one hv
  have hd : slope p (-v)=p.e-2*p.C*v+(2*c₂ p-c₁ p*v)/v^3 := by
    unfold Confinement.slope;field_simp;ring
  rw [hd]
  have hq : 2*c₂ p-c₁ p*v<0 := by linarith only [h.push_pole,mul_le_mul_of_nonneg_left hv h.c_pos.le]
  linarith only [he,mul_nonneg hc hm.le,div_neg_of_neg_of_pos hq (pow_pos hm 3)]

theorem Area.left_zero (h : Area p) (hc : p.C<0) (hv : 1≤v) (hr : p.R (-v)=0) :
    0<slope p (-v) := by
  have hu := lt_of_le_of_ne hv (fun e => h.R_one.ne' (e.symm ▸ hr))
  have hw := zero_lt_one.trans hu
  have he : (v-1)*(-(2+v)*slope p (-1)-v*(1+2*v)*slope p (-v)) =
      ((2+v)+v*(1+2*v))*(p.R (-v)-p.R (-1))+(v-1)^3*(2*(1+v)*p.C-c₁ p/v) := by
    rw [p.R_expand (neg_ne_zero.mpr hw.ne'),p.R_expand (by norm_num : (-1:ℝ)≠0)]
    unfold Confinement.slope c₁ c₂
    field_simp;ring
  have hm : 2*(1+v)*p.C-c₁ p/v<0 := sub_neg.mpr
    ((mul_neg_of_pos_of_neg (by positivity) hc).trans (div_pos h.c_pos hw))
  have hn : (v-1)*(-(2+v)*slope p (-1)-v*(1+2*v)*slope p (-v))<0 := by
    rw [he,hr,zero_sub]
    exact add_neg (mul_neg_of_pos_of_neg (by positivity) (neg_neg_of_pos h.R_one))
      (mul_neg_of_pos_of_neg (pow_pos (sub_pos.mpr hu) _) hm)
  have hx := neg_of_mul_neg_right hn (sub_nonneg.mpr hv)
  exact pos_of_mul_pos_right ((mul_pos_of_neg_of_neg (by linarith) h.start).trans (sub_neg.mp hx)) (by positivity)

structure Crash (p : Params) (v : ℝ) : Prop where
  positive : 0<p.q
  low : 0<v
  high : v<1
  zero : p.R (-v)=0
  flat : slope p (-v)=0

theorem Area.crash (h : Area p) (he : p.field.eval m=0) (hy : 0<m.2) (hd : 0<p.field.det m)
    (hs : ¬SimpleZeros (Bautin.model p)) : ∃ v,Crash p v := by
  have hq := h.ne.lt_or_gt.resolve_left fun hq => hs (h.negative_simple hq he hy hd)
  unfold SimpleZeros at hs
  push Not at hs
  obtain ⟨z,hz,h₀⟩ := hs
  rw [←evalu] at hz
  rw [←field_det,model_field] at h₀
  obtain ⟨hn,_,hR,hh,_⟩ := axis_zero h hz
  rcases hn.lt_or_gt with hv|hv
  swap
  · exact (hd.ne' ((h.same hz he hv hy h₀.ge hd.le) ▸ h₀)).elim
  rw [hh,mul_eq_zero] at h₀
  have hflat := h₀.resolve_left (neg_ne_zero.mpr hn)
  let v := -z.2
  have hy : -v=z.2 := neg_neg _
  rw [←hy] at hflat hR
  refine ⟨v,hq,neg_pos.mpr hv,lt_of_not_ge ?_,hR,hflat⟩
  intro ha
  rcases le_or_gt 0 p.C with hc|hc
  · exact (h.left_slope hc ha).ne hflat
  exact (h.left_zero hc ha hR).ne' hflat

end Chambers.Ascend.Basin
