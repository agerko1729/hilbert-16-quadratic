import CrestCross261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Crest
open FourCycles (Params Loop)
open Ascend.Basin (Area Patch code form)
open Chambers.Affine
variable {p:Params} {s z:Plane} {L:Loop p.field} {M:ℝ}
open Wheel Strand.March
variable {f:Coeff} {x:Plane} {G:Set Plane} {r:ℝ}
open Ascend.Basin.Turn
open FourCycles (Surrounds launch)
open FourCycles.One.Stable (Cross)
open ChamberFlightRadius (euclid diameterPair)
variable {m:Plane} {J:ℝ}

open FourCycles (rayReturn)
open Ascend.Basin (δ)
abbrev Chart:=Patch×Plane
def mid (v:Chart):Coeff:= central (form v.1) v.2
theorem mid_cont:Continuous mid:=by
  unfold mid Ascend.Basin.Turn.central form
  apply continuous_pi;intro i;fin_cases i <;> simp <;> fun_prop

theorem gap (hp:p.saddleRange) (he:p.field.eval m=0) (hj:Ascend.Basin.Vale.Core p m J):
    ∃ H>J,∀ᶠ v : Chart in 𝓝 (code p,m), ∀ r≥J,Cross (form v.1) v.2 r → H<r:=by
  have hv:=hp.2.2.2
  have hf:ContinuousAt (fun z:Patch=>FourCycles.Flow.coefficients (form z).field) (code p):=by
    apply continuousAt_pi.mpr
    intro i
    fin_cases i <;> simp [FourCycles.Flow.coefficients,form,Params.field] <;> fun_prop (disch:=exact hv)
  have hw:ContinuousAt (fun x:Chart×ℝ=>((FourCycles.Flow.coefficients (form x.1.1).field,x.1.2),x.2)) ((code p,m),J):=
    ((hf.comp_of_eq continuousAt_fst.fst rfl).prodMk continuousAt_fst.snd).prodMk continuousAt_snd
  have ht:=((hj.2.1 J ⟨hj.1,le_rfl⟩).family he).1.continuousAt.comp_of_eq hw rfl
  have hd:∀ᶠ x:Chart×ℝ in 𝓝 ((code p,m),J),δ (form x.1.1) x.1.2 x.2<0:=
    ht.eventually_lt_const hj.2.2
  obtain ⟨V,hV,S,hS,hVS⟩:=mem_nhds_prod_iff.mp hd
  obtain ⟨a,b,hab,hi⟩:=mem_nhds_iff_exists_Ioo_subset.mp hS
  obtain ⟨H,hH,hb⟩:=exists_between hab.2
  refine ⟨H,hH,?_⟩
  filter_upwards [hV] with v hv r hr hu
  by_contra! hn
  have ht:δ (form v.1) v.2 r<0:=hVS (show (v,r)∈V×ˢS from ⟨hv,hi ⟨hab.1.trans_le hr,hn.trans_lt hb⟩⟩)
  exact (sub_neg.mp ht).ne hu.fix
end Chambers.Crest