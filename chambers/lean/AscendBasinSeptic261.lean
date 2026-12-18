import AscendBasinAdvance261
import AscendBasinQuintic261
import AscendBasinBand261
import AscendBasinMove261
import AscendShelfLanding261

/-! Every clear minimizing chart of a triple chamber
gives an attached septic. A failure of global coverage therefore
requires a singular minimum at every applicable negative index chart. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
variable {p : Params}

theorem Mark.lower (h : Mark p) (hp : 5<Focused.strength p) (hu : Clear p) (h₁ : Hopf.first (model p) (vertex p)=0)
    (hb : (p.field.nest (vertex p)).Nonempty) {V : Set (Coeff × Plane)} (hV : V∈𝓝 (model p,vertex p)) :
    ∃ v a, v.1<p.A ∧ p.e<v.2.1 ∧ (model (fit p v),a)∈V ∧ (fit p v).field.trace a<0 ∧
      model (fit p v)∈U ∧ Area (fit p v) ∧ Nonempty (Stack (fit p v) a) := by
  have hc : (hits p.field (vertex p)).Nonempty := by
    by_contra! he
    have hx := nest_hits p (vertex p)
    rw [he,encard_empty,nonpos_iff_eq_zero,encard_eq_zero] at hx
    exact hb.ne_empty hx
  obtain ⟨r,hr,hf⟩ := hc
  obtain ⟨x,R,hspan⟩ := h.signs h₁ (show Cross p (vertex p) r from
    ⟨h.zero,h.range.1,hr,sub_eq_zero.mp hf⟩)
  let a := fun w => vertex (fit p w)
  have h₀ : Band (fit p (base p)) (a (base p)) x R := hspan
  have ht : AnalyticAt ℝ a (base p) := vertex_reg p (base p)
  have hc := (fit_cont p).continuousAt.prodMk ht.continuousAt
  have hnear : ∀ᶠ w in 𝓝 (base p), V∈𝓝 (model (fit p w),a w) :=
    hc.eventually (eventually_eventually_nhds.mpr hV)
  obtain ⟨v,ha,he,ht,hn,hs,hv,hw⟩ := h.move hp h₁ ((h₀.keep ht h.zero).and (hnear.and (hu.zone h.toArea.infinity)))
  obtain ⟨j,m,hv,hs⟩ := hs.lift ht hw ht.zero ht.toArea.pos ht.weak ht.positive hn hv
  exact ⟨(v.1,v.2.1,j),m,ha,he,hv,hs⟩


namespace Peak
variable {E : ℝ} (h : Peak p E) (he : E≤floor p) (hcl : Clear h.chart)

theorem access : (model h.chart,h.src)∈closure {z | z∈sunlit ∧ JoinedIn U (model p) z.1} :=
  mem_closure_of_tendsto h.lands (Eventually.of_forall
    (fun n => ⟨sunlit_of_stack (h.nests n) (h.members n).2.2.1.target_mem (h.sink n),(h.members n).2.2.1⟩))

include he hcl in
theorem full : Focused.strength h.chart=5 := by
  have hu : 5≤Focused.strength h.chart := h.range.strength
  rcases hu.eq_or_lt with ht|ht
  · exact ht.symm
  have h₁ := h.first_zero he hcl
  obtain ⟨hh,hf⟩ := h.range.at_vertex h.zero h.upper (h.weak he hcl)
  change h.src=vertex h.chart at hh
  change Mark h.chart at hf
  have hv : Hopf.first (model h.chart) (vertex h.chart)=0 := hh ▸ h₁
  have h₂ := hf.second hv ht
  have hs := hf.simple hv hcl
  rw [←hh] at h₂ hs
  have hb : ((field (model h.chart)).nest h.src).encard≤1 := by
    rw [model_field]
    exact hf.unique hv h.upper h.zero
  obtain ⟨hc,V,hV,hconn⟩ := quintic_end hs h₁ h₂ hb
    (closure_mono (fun _ hz => hz.1) h.access)
  obtain ⟨z,hz,hr,hjoin⟩ := mem_closure_iff_nhds.mp h.access V hV
  rw [hh,model_field] at hc
  rw [hh] at hV
  obtain ⟨v,a,ha,hb,hm,htr,hu,har,⟨s⟩⟩ := hf.lower ht hcl hv hc hV
  have hj := hjoin.trans (hconn z ⟨hr,hz⟩ (model (fit h.chart v),a) ⟨sunlit_of_stack s hu htr,hm⟩)
  have hg : v∈hill p E := ⟨ha.le.trans h.initial,h.barrier.trans hb.le,hj,har,a,htr,⟨s⟩⟩
  exact (ha.not_ge (h.least v hg)).elim

include he hcl in
theorem reaches {x : U} (hj : JoinedIn U x.val (-(model p))) :
    ConnectedComponents.mk x∈Bautin.attached :=
  h.attach hcl (h.weak he hcl) (h.first_zero he hcl) (h.full he hcl) hj
end Peak

theorem obstruction {x : U} {m : Plane} (hz : (x.val,m)∈Bautin.Lane)
    (ha : angularTag x.val=3) (hn : (field x).cycles.encard=3)
    (ho : ConnectedComponents.mk x∉Bautin.attached) :
    ∃ p : Params, JoinedIn U x.val (-(model p)) ∧ Win p ∧
      (∀ E, E≤floor p → E≤p.e → ∃ h : Peak p E, ¬Clear h.chart) := by
  obtain ⟨p,a,⟨s⟩,h|h⟩ := three_frame hz ha
  · exact (ho (Shelf.larger_attached s h.1 h.2.1 hn h.2.2)).elim
  have hu := (neg_U _).mp h.2.2.target_mem
  refine ⟨p,h.2.2,⟨hu,area h.1 s,a,h.2.1,⟨s⟩⟩,?_⟩
  intro E he he'
  obtain ⟨k⟩ := minimize h.1 s h.2.1 hu he'
  exact ⟨k,fun hk => ho (k.reaches he hk h.2.2)⟩
end Chambers.Ascend.Basin
