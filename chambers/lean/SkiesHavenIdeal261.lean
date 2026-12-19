import SkiesHavenTrip261
import AscendValeFold261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open Peak (tail tail_le)
structure Ideal (v:Deck) (f:Coeff) (p:Params):Prop extends Mark p where
  fit : v.fit p
  lift : 0<v.L p
  left : v.left<0
  lower : ∀ u,v.Linking u f → p.A≤u.A
structure Squall (v:Deck) (f:Coeff) (p:Params) where
  z:ℕ→Params
  x:ℕ→ℝ
  r:ℝ
  joins:∀n,v.Linking (z n) f
  down:∀n,Down (z n) (x n)
  params:Tendsto (fun n=>code (z n)) tail (𝓝 (code p))
  roots:Tendsto x tail (𝓝 r)
  land:r=0 ∨ Cross p (vertex p) r

theorem vertex_ct (h:Index p):ContinuousAt (fun z:Patch=>vertex (form z)) (code p):=by
  have hv:=h.bank.ne'
  unfold vertex Params.t Basin.form
  fun_prop (disch:=exact hv)
theorem ideal (h:v.Linking p f) (hn:¬Coast.Gust.Basis (-1) f):∃u,Ideal v f u ∧ Nonempty (Squall v f u):=by
  let S:=band v f p.A
  have hp:code p∈closure S:=subset_closure ⟨le_rfl,h⟩
  have hc:=compact_band h.1.1 hn p.A
  obtain ⟨z,hz,hm⟩:=hc.exists_isMinOn ⟨_,hp⟩ (show Continuous (fun z:Patch=>z.2.1) by fun_prop).continuousOn
  let u:=form z
  have he (a) (ha:v.Linking a f):u.A≤a.A:=by
    rcases le_total a.A p.A with hi|hi
    · exact hm (subset_closure (show code a∈S from ⟨hi,ha⟩))
    exact (hm hp).trans hi
  obtain ⟨b,hb,hj⟩:=mem_closure_iff_seq_limit.mp hz
  let a:=fun n=>form (b n)
  have hw(n):v.Linking (a n) f:=(hb n).2
  have hl(n):Mark (a n):=((hw n).sector hn).1
  have ht:Tendsto (fun n=>code (a n)) atTop (𝓝 (code u)):=hj
  have hg:v.fit u:=⟨tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hw n).1.1.1)) ht.fst_nhds.fst_nhds,
    tendsto_nhds_unique (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hw n).1.1.2)) ht.fst_nhds.snd_nhds⟩
  have hi:Index u:=by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩:Index p:=(h.sector hn).1.toArea.toIndex
    have hh:u.q=p.q:=hg.1.symm.trans h.1.1.1
    have hy:u.C=p.C:=hg.2.symm.trans h.1.1.2
    have hθ:u.θ=p.θ:=by simp only [Params.θ,Params.k,hh,hy]
    exact ⟨hh.symm ▸ h₁,hh.symm ▸ h₂,hh.symm ▸ h₃,hy.symm ▸ h₄,hθ.symm ▸ h₅⟩
  have ha:=Area.closed hi ht (Eventually.of_forall fun n=>(hl n).toArea)
  have hm:Mark u:=⟨ha,tendsto_nhds_unique ((params_cont (v:=code u) hi ha.pos).1.tendsto.comp ht)
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n=>(hl n).pole.symm))⟩
  have hd:0≤v.L u:=ge_of_tendsto (v.L_cont.continuousAt.tendsto.comp ht) (Eventually.of_forall fun n=>(hw n).1.2.2.1.le)
  refine ⟨u,⟨hm,hg,hd.lt_of_ne (v.unbroken u hg ha).symm,h.1.2.2.2,he⟩,?_⟩
  choose x hx using fun n=>(hw n).down hn
  let d:Light:=⟨u,vertex u,ha,hm.zero,ha.pos,hm.positive,a,fun n=>vertex (a n),ht,
    (vertex_ct hi).tendsto.comp ht,x,fun n=>(hx n).1,fun n=>(hx n).2⟩
  obtain ⟨φ,hφ,c,hr,hc⟩:=d.mid_tight (hg.1 ▸ v.tilt)
  exact ⟨⟨a∘φ,x∘φ,c,fun n=>hw _,fun n=>hx _,(ht.comp hφ.tendsto_atTop).mono_left tail_le,hc,hr⟩⟩
end Chambers.Skies.Median.Haven