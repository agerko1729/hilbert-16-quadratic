import CrestBeyond261
import AscendValeBranch261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Crest
open FourCycles (Params)
open FourCycles.Confinement (slope slope_deriv c₁ c₂ det_eq)
open Ascend.Basin (Area Patch code form)
variable {p:Params} {y u:ℝ}

def cut (p:Params) (y u:ℝ):=p.C*(u+y)+p.e-c₁ p/(u*y)-c₂ p*(u+y)/(u^2*y^2)
theorem wrap (p:Params) (hy:y≠0) (hu:u≠0): p.R u-p.R y=(u-y)*cut p y u:=by
  unfold Params.R
  rw [p.xNull_eq,p.xNull_eq]
  unfold cut c₁ c₂;field_simp;ring
theorem tips (ha:1<p.A) (ht:0<p.t) (hc:0<p.C) (hy:0<y) (hu:y<u)
    (hh:slope p y<0) (hd:p.R y≤p.R u):0<slope p u:=by
  have hz:=hy.trans hu
  have hi:0≤cut p y u:=by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hu)
    rw [←wrap p hy.ne' hz.ne'];exact sub_nonneg.mpr hd
  suffices h:0<slope p u-cut p y u by linarith only [hi,h]
  rcases le_total 0 p.q with hq|hq
  · have hb:0<c₁ p:=mul_pos (mul_pos (sub_pos.mpr ha) (zero_lt_one.trans ha)) ht
    have hv:0≤c₂ p:=by unfold c₂;positivity
    rw [show slope p u-cut p y u=(u-y)*(p.C+c₁ p/(u^2*y)+c₂ p*(2*y+u)/(u^3*y^2)) by
      unfold FourCycles.Confinement.slope cut;field_simp;ring]
    exact mul_pos (sub_pos.mpr hu) (by positivity)
  have hv:c₂ p≤0:=mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hq (sq_nonneg _)) (sq_nonneg _)
  have hs:0<p.C-c₂ p/(u^2*y^2):=sub_pos.mpr ((div_nonpos_of_nonpos_of_nonneg hv (by positivity)).trans_lt hc)
  apply pos_of_mul_pos_right _ hz.le
  rw [show u*(slope p u-cut p y u)=y*(cut p y u-slope p y)+(u-y)^2*(p.C-c₂ p/(u^2*y^2)) by
    unfold FourCycles.Confinement.slope cut;field_simp;ring]
  exact add_pos_of_pos_of_nonneg (mul_pos hy (sub_pos.mpr (hh.trans_le hi))) (mul_nonneg (sq_nonneg _) hs.le)

theorem tail (hc:0<p.C) (hy:0<y):∃ u>y,0<p.R u:=by
  let g:=fun t:ℝ=>c₂ p*t^4+c₁ p*t^3+(p.j-p.A*p.t)*t^2+p.e*t+p.C
  have hg:Continuous g:=by unfold g;fun_prop
  have hh:0<g 0:=by simpa [g] using hc
  obtain ⟨t,ht,hh⟩:=((show ∀ᶠ t:ℝ in 𝓝[>] 0,t∈Ioo 0 y⁻¹ from Ioo_mem_nhdsGT (inv_pos.mpr hy)).and
    ((hg.continuousAt.eventually_const_lt hh).filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨t⁻¹,?_,?_⟩
  · exact (lt_inv_comm₀ hy ht.1).mpr ht.2
  have he:g t=t^2*p.R t⁻¹:=by
    have hn:=ht.1.ne'
    unfold g Params.R c₁ c₂
    rw [p.xNull_eq];field_simp;ring
  rw [he] at hh
  exact pos_of_mul_pos_right hh (sq_nonneg _)

theorem roof (h:Area p) (hc:0<p.C):∃u>p.A,p.R u=0 ∧ 0<slope p u:=by
  obtain ⟨v,hv,hr⟩:=tail hc h.pos
  have hh:=eventually_nhdsWithin_sign_eq_of_deriv_pos (f:=fun y=>p.R p.A-p.R y)
    (by rw [((slope_deriv p h.pos.ne').const_sub _).deriv];exact neg_pos.mpr h.end_slope) (sub_self _)
  obtain ⟨b,hb,he⟩:=((show ∀ᶠ b in 𝓝[>] p.A,b∈Ioo p.A v from Ioo_mem_nhdsGT hv).and
    (hh.filter_mono nhdsWithin_le_nhds)).exists
  have hl:=sub_pos.mp (sign_eq_one_iff.mp (he.trans (sign_pos (sub_pos.mpr hb.1))))
  have H:ContinuousOn p.R (Icc b v):=fun z hz=>
    (slope_deriv p ((h.pos.trans hb.1).trans_le hz.1).ne').continuousAt.continuousWithinAt
  obtain ⟨u,hu,hR⟩:=intermediate_value_Icc hb.2.le H ⟨hl.le.trans h.R_A,hr.le⟩
  have ht:=hb.1.trans_le hu.1
  exact ⟨u,ht,hR,tips (by linarith only [h.large]) h.t_pos hc h.pos ht h.end_slope (by rw [hR]; exact h.R_A)⟩
end Chambers.Crest