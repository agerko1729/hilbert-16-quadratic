import HingePierHome261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Hinge
open Affine
open Ore.Gust (Vec raw power)
namespace Pier
variable {f g:Coeff} {m z w u v:Plane} {M N:Matrix2} {p q:Vec} {s t:ℝ}
open FourCycles (Params)
open Ascend.Basin (Mark Area)
open Bautin (model)
open Ascend (vertex omega)
variable {b:Params}
open Ascend (Base fit)
open Ascend.Basin (fill fill_cont from_area margin_cont)
variable {v:Base}

theorem window (h:Mark b) (hq:b.q<0):b.β≤(1+b.A)^2*b.θ:=by
  have ht:0≤Ascend.score b:=nonneg_of_mul_nonneg_right
    (h.first ▸ mul_nonneg (pow_pos h.freq_pos 3).le h.nonneg) h.pos
  have hh:=mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hq h.pos) (h.theta.trans h.toArea.back)
  apply le_of_mul_le_mul_left _ h.k_pos
  unfold Ascend.score at ht
  linarith only [ht,hh]
def coast (b:Params):Set Base:={v|v.1≤b.A ∧ Go (fit b v)}
theorem compact (hp:Mark b) (hq:b.q<0):IsCompact (closure (coast b)):=by
  let K:=|b.C+(1+b.q)*b.t^2| *(1+|b.A|)+(1+b.A)^2*b.θ
  let S:=Icc (0:ℝ) b.A ×ˢ (Icc (-K) K ×ˢ {(0:ℝ)})
  have hs:IsCompact S:=isCompact_Icc.prod (isCompact_Icc.prod isCompact_singleton)
  have hc:=hs.image (fill_cont b)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  rintro v ⟨hv,ha,_⟩
  let u:=fit b v
  have hx:0<v.1:=ha.pos
  have he:=u.interpolate_e ha.pos ha.bank.ne'
  rw [ha.pole,sub_zero] at he
  change v.2.1=(b.C+(1+b.q)*b.t^2)*(1-v.1)-u.β at he
  have ht:0≤u.β:=(ha.theta.trans ha.toArea.back).le
  have hu:u.β≤(1+b.A)^2*b.θ:=by
    apply (window ha hq).trans
    change (1+v.1)^2*b.θ≤_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hx]) (by linarith only [hv]) _) hp.theta.le
  have hn:|v.2.1|≤K:=by
    rw [he]
    refine (abs_sub ..).trans (add_le_add ?_ (by rw [abs_of_nonneg ht];exact hu))
    rw [abs_mul];apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply abs_le.mpr;constructor <;>linarith only [hx,hv,le_abs_self b.A]
  exact ⟨(v.1,v.2.1,u.α),⟨⟨hx.le,hv⟩,abs_le.mp hn,ha.pole⟩,from_area ha.toArea⟩
theorem carry (hp:Mark b) (hq:b.q<0) (hv:v∈closure (coast b)):Go (fit b v):=by
  obtain ⟨a,ha,ht⟩:=mem_closure_iff_seq_limit.mp hv
  let u:=fit b v
  have hg(i:ℕ):Go (fit b (a i)):=(ha i).2
  have hu:Area u:=Area.survives hp.toArea.toIndex ht (fun i=>(hg i).1.toArea)
  have hk:Mark u:=⟨hu,tendsto_nhds_unique ((margin_cont hp.toArea.toIndex hu.pos).1.tendsto.comp ht)
    (tendsto_const_nhds.congr' (.of_forall (fun i=>(hg i).1.pole.symm)))⟩
  obtain ⟨z,hz⟩:=Crest.tip hu (hu.negative_C hq)
  have hh:=top hk hq hz
  obtain ⟨r,hr,he⟩:=companion hh.hot
  have h₁:=((Ascend.fit_cont b).tendsto v).comp ht
  have h₂:=((mark_cont b).tendsto v).comp ht
  refine ⟨hk,z,hh,isClosed_closure.mem_of_tendsto (hh.cont.tendsto.comp (h₁.prodMk_nhds (h₂.prodMk_nhds (hr.comp h₁)))) ?_⟩
  filter_upwards [h₁.eventually he] with i hi
  exact ((hg i).any hq hi).2
def Bottom (b:Params):Prop:=Go b ∧ b.q<0 ∧ ∀v,Go (fit b v)→b.A≤v.1
theorem Go.bottom (h:Go b) (hq:b.q<0):∃b,Bottom b:=by
  have hh:Ascend.base b∈coast b:=⟨le_rfl,h⟩
  obtain ⟨v,hv,hmin⟩:=(compact h.1 hq).exists_isMinOn ⟨_,subset_closure hh⟩ continuous_fst.continuousOn
  refine ⟨fit b v,carry h.1 hq hv,hq,?_⟩
  intro w hw
  rcases le_total w.1 b.A with hj|hj
  · exact hmin (subset_closure ⟨hj,hw⟩)
  exact (hmin (subset_closure hh)).trans hj

end Pier

end Chambers.Hinge
