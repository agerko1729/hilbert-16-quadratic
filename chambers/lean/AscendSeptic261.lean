import AscendQuintic261
import AscendWeakCut261
import AscendSigns261
import AscendSheet261

/-! Every saturated upper chamber in the one-direction chart
accumulates at a cleared weak focus of order three. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
variable {p : Params}

theorem ceiling_strength {B : FourCycles.Positive.Profile} (h : Box p B) (hp : OneSide p) :
    Focused.strength p≤5 := by
  have hq := hp.left
  have h₁ : 0<1+2*p.q := by positivity
  have hv : FourCycles.One.largeRadius p=(4-2*p.q)/(1+2*p.q) := by
    change 2*(1+2*((1-p.q)/p.q))/(3+(1-p.q)/p.q)=_
    rw [show 3+(1-p.q)/p.q=(1+2*p.q)/p.q by field_simp;ring]
    field_simp
    ring
  have ha := h.radius
  rw [hv,le_div_iff₀ h₁] at ha
  unfold Focused.strength
  linarith only [ha]

theorem Focused.above (h : Focused p) (hp : OneSide p) (h₁ : Hopf.first (model p) (vertex p)=0)
    (hb : (p.field.nest (vertex p)).Nonempty) {V : Set (Coeff × Plane)} (hV : V∈𝓝 (model p,vertex p)) :
    ∃ v a, p.A<v.1 ∧ p.e<v.2.1 ∧ (model (fit p v),a)∈V ∧ Nonempty (Stack (fit p v) a) := by
  have hc : (hits p.field (vertex p)).Nonempty := by
    by_contra! he
    have hx := nest_hits p (vertex p)
    rw [he,encard_empty,nonpos_iff_eq_zero,encard_eq_zero] at hx
    exact hb.ne_empty hx
  obtain ⟨r,hr,hf⟩ := hc
  obtain ⟨x,R,hspan⟩ := h.signs h₁.ge (show Cross p (vertex p) r from
    ⟨h.zero,h.range.1,hr,sub_eq_zero.mp hf⟩)
  let a := fun w => vertex (fit p w)
  have h₀ : Span (fit p (base p)) (a (base p)) x R := hspan
  have ht : AnalyticAt ℝ a (base p) := vertex_reg p (base p)
  have hc := (fit_cont p).continuousAt.prodMk ht.continuousAt
  have hnear : ∀ᶠ w in 𝓝 (base p), V∈𝓝 (model (fit p w),a w) :=
    hc.eventually (eventually_eventually_nhds.mpr hV)
  obtain ⟨v,ha,he,hu,ht,hn,hs,hv⟩ := h.move hp h₁ ((h₀.keep ht h.zero).and hnear)
  obtain ⟨j,m,hv,hs⟩ := hs.lift hu ht.zero hu.pos ht.weak ht.positive hn hv
  exact ⟨(v.1,v.2.1,j),m,ha,he,hv,hs⟩

namespace Last
variable {E : ℝ} (h : Last p E) (hp : OneSide p) (he : E≤3*p.C)

include hp in
theorem access : (model h.chart,h.src)∈closure {z | z∈fired ∧ JoinedIn U (model p) z.1} :=
  mem_closure_of_tendsto h.lands (Eventually.of_forall
    (fun n => ⟨(h.nests n).fired (h.mirror n hp),(h.members n).2.2.1⟩))

include hp he in
theorem full : Focused.strength h.chart=5 := by
  have hu : Focused.strength h.chart≤5 := ceiling_strength h.box h.range
  rcases hu.eq_or_lt with ht|ht
  · exact ht
  have h₁ := h.first_zero hp he
  have hf := h.focused hp he
  have hh := h.at_vertex hp he
  have hv : Hopf.first (model h.chart) (vertex h.chart)=0 := hh ▸ h₁
  have h₂ := hf.second hv ht
  rw [←hh] at h₂
  have hb : ((field (model h.chart)).nest h.src).encard≤1 := by
    rw [model_field]
    exact hf.unique hv.ge h.upper h.zero
  obtain ⟨hc,V,hV,hconn⟩ := quintic_end (h.simple hp he h₁.ge) h₁ h₂ hb
    (closure_mono (fun _ hz => hz.1) (h.access hp))
  obtain ⟨z,hz,hr,hjoin⟩ := mem_closure_iff_nhds.mp (h.access hp) V hV
  rw [hh,model_field] at hc
  rw [hh] at hV
  obtain ⟨v,a,ha,hb,hm,⟨s⟩⟩ := hf.above h.range hv hc hV
  have hq := one_fit h.range (h.range.pos.trans ha)
  have hj := hjoin.trans (hconn z ⟨hr,hz⟩ (model (fit h.chart v),a) ⟨s.fired hq,hm⟩)
  have hg : v∈eligible p E := ⟨h.initial.trans ha.le,h.barrier.trans hb.le,hj,a,⟨s⟩⟩
  exact (ha.not_ge (h.greatest v hg)).elim

include hp he in
theorem septic : Hopf.SimpleMark (model h.chart) h.src ∧ Hopf.first (model h.chart) h.src=0 ∧
    Hopf.second (model h.chart) h.src=0 ∧ Hopf.third (model h.chart) h.src<0 := by
  have h₁ := h.first_zero hp he
  refine ⟨h.simple hp he h₁.ge,h₁,?_⟩
  rw [h.at_vertex hp he] at h₁ ⊢
  exact (h.focused hp he).third h₁ (h.full hp he)

end Last
end Chambers.Ascend
