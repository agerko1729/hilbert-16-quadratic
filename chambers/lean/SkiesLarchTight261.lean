import SkiesLarchAbove261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Larch
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)

open Chambers.Affine
open Peak (tail tail_le)
theorem Bank.cool (h:Bank p) (ht:0<p.θ) (he:p.q<1/3):Birch.Cool p:=⟨h.toRest,ht,h.broad,he⟩
theorem Sap.area (h:Sap v p) (ht:0<p.θ):Area p:=by
  have hv:=h.tree.cool ht ((h.angle.resolve_left ht.not_gt).2)
  apply Haven.necessary hv.small hv.pole hv.away hv.zero hv.pos
  intro e
  obtain ⟨x,hx⟩:=h.cross
  exact (Birch.up e hx).not_gt (h.falls _ hx)
def Reaches (v:Deck) (p:Params):=code p∈closure {z:Patch|Sap v (form z)}
structure Path (v:Deck) (p:Params) where
  mark:Mark p
  r:ℝ
  land:r=0∨Cross p (vertex p) r
  ceiling:∀y,Top (model p) (vertex p) y→y≤r
theorem Reaches.tight (h:Reaches v p) (ht:Birch.Cool p) (hf:v.fit p):Nonempty (Path v p):=by
  obtain ⟨a,ha,hb⟩:=mem_closure_iff_seq_limit.mp h
  let b:=fun n=>form (a n)
  have hh(n):Sap v (b n):=ha n
  have hθ(n):0<(b n).θ:=by
    rw [show (b n).θ=p.θ by simp only [Params.θ,Params.k,←(hh n).proper.1.1,←(hh n).proper.1.2,←hf.1,←hf.2]]
    exact ht.angle
  have hu:Tendsto (fun n=>code (b n)) atTop (𝓝 (code p)):=hb
  have hv:=Area.closed ht.index hu (Eventually.of_forall fun n=>(hh n).area (hθ n))
  have hm:Mark p:=⟨hv,ht.pole⟩
  choose x hx using fun n=>(hh n).cross
  let d:Light:=⟨p,vertex p,hv,hm.zero,hv.pos,hm.positive,b,fun n=>vertex (b n),hu,
    (vertex_ct ht.index).tendsto.comp hu,x,hx,fun n=>((hh n).falls _ (hx n)).le⟩
  obtain ⟨φ,hφ,c,hr,hc⟩:=d.mid_tight ht.left
  refine ⟨⟨hm,c,hr,fun y hy=>?_⟩⟩
  have hF:ContinuousAt (fun z:Patch=>(model (form z),vertex (form z))) (code p):=
    (model_cont (v:=code p) ht.index).prodMk (vertex_ct ht.index)
  have hj:∀ᶠz:Coeff×Plane in 𝓝 (model p,vertex p),vel z.1 z.2=0→Top z.1 z.2 y:=
    hy.stays ((evalu ..).symm.trans hm.zero) ((Ascend.trace ..).symm.trans hm.weak)
      (by rw [←field_det,model_field];exact hm.positive)
  apply ge_of_tendsto hc
  filter_upwards [((hu.comp hφ.tendsto_atTop).mono_left tail_le).eventually (hF.eventually hj)] with i hi
  exact (hh _).before (hx _) (hi ((evalu ..).symm.trans (hh _).tree.zero))
theorem Path.all_down (h:Path v p) (hg:0<grade p):
    Dune.Arch.Falling p (vertex p)∧∃x,Cross p (vertex p) x:=by
  have ht:=h.mark
  have hu:Cross p (vertex p) h.r:=by
    rcases h.land with he|he
    swap;exact he
    obtain ⟨H⟩:=(Vale.point_trace ht).sectionFlow
    let c:=fun s:ℝ=>((FourCycles.Flow.coefficients (field (model p)),vertex p),s)
    have hc:Continuous c:=by unfold c;fun_prop
    have hh:=((hc.tendsto 0).eventually (FourCycles.Confinement.Hopf.hasRay H (Vale.point_trace ht))).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
    obtain ⟨r,hr,hh⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp hh
    obtain ⟨L,hL,hw⟩:=Vale.up_test ht hg hr
    have hv:Top (model p) (vertex p) L:=by
      unfold Top;rw [model_field];refine ⟨hL.1,fun y hy=>?_,hw⟩
      have hv:=hh ⟨hy.1,hy.2.trans_lt hL.2⟩
      simp only [c,FourCycles.Flow.field_coefficients,model_field] at hv
      exact hv ht.zero hy.1
    exact ((hL.1.not_ge (he ▸ h.ceiling L hv))).elim
  have ho(x)(hx:Cross p (vertex p) x)(hh:0≤deriv (δ p.field (vertex p)) x):x<h.r:=by
    obtain ⟨R,hR,hv⟩:=above ht hg hx hh
    exact hR.trans_le (h.ceiling R hv)
  have hd:deriv (δ p.field (vertex p)) h.r<0:=lt_of_not_ge fun hh=>(ho h.r hu hh).false
  obtain ⟨J,_,hj,hg',_⟩:=Vale.first_range hu hd (lt_add_one h.r)
  exact ⟨fun x hx=>lt_of_not_ge fun e=>before_up ht hg hx e hg' ((ho _ hx e).trans hj),_,hu⟩
end Chambers.Skies.Median.Haven.Larch