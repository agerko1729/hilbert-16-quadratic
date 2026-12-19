import PorticoRaised261
import PorticoCatch261
import AscendValePace261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
variable {V:Plane→Plane} {d:Coeff}
open FourCycles (launch)
open FourCycles.Confinement (HasRay)
def Spark (f:Coeff) (K:Set Plane):=∃ x y,HasRay (field f) 0 x ∧ x<ret f x ∧ ret f x<y ∧ peg y∈inner K
theorem steady (hz:vel f 0=0) (hx:HasRay (field f) 0 x):ContinuousAt (fun g=>ret g x) f:=by
  have hs:ContinuousAt (fun g:Coeff=>((g,(0:Plane)),x)) f:=by fun_prop
  have hc:ContinuousAt (fun g:Coeff=>ret g x-x) f:=
    (Ascend.Basin.Vale.passes ((field_eval ..).trans hz) hx).1.continuousAt.comp_of_eq hs rfl
  have ht:ContinuousAt (fun g:Coeff=>ret g x-x+x) f:=hc.add continuousAt_const
  simpa only [sub_add_cancel] using ht
theorem aim (he:peg y∈inner K) (hx:0<x) (hy:x≤y):peg x∈inner K:=by
  have hp:=hx.trans_le hy
  intro r hr
  rw [peg,←Wheel.Wash.peg_ratio hp.ne' (a:=x),smul_smul]
  exact he _ ⟨mul_nonneg hr.1 (div_pos hx hp).le,mul_le_one₀ hr.2 (div_pos hx hp).le ((div_le_one hp).mpr hy)⟩
theorem Lift.fall (h:Lift f d K V) (e:Guard f K) (he:(zeros f).Finite) (hs:Spark f K):
    ∀ᶠk:Key in 𝓝 (0,d),0<k.1→(0:Plane)∈(field (path f k)).good→Fall (path f k):=by
  obtain ⟨R,hR⟩:=e.compact_inner.isBounded.subset_ball (0:Plane)
  obtain ⟨x,y,hx,hu,hv,hm⟩:=hs
  have hp:Continuous (path f):=by unfold path;fun_prop
  have ht:Tendsto (fun k:Key=>ret (path f k) x) (𝓝 (0,d)) (𝓝 (ret f x)):=
    (steady e.base hx).tendsto.comp (by simpa only [start] using hp.tendsto (0,d))
  have ha:Continuous (fun u:Key×ℝ=>warp V u.1.1 (peg u.2)):=
    h.cp.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hb:∀ᶠk:Key in 𝓝 (0,d),∀r∈Icc x y,warp V k.1 (peg r)∈inner K:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro r hr
    have hh:=aim hm (hx.pos.trans_le hr.1) hr.2
    rw [←stand (V:=V) (p:=peg r)] at hh
    exact (ha.tendsto ((0,d),r)).eventually ((inner_open e.finiteSize.isClosed).mem_nhds hh)
  filter_upwards [h.raised e hR he,hb,ht.eventually_const_lt hu,ht.eventually_lt_const hv] with k ha hb hu hv hp hg
  apply (ha hp ((field_eval ..).symm.trans hg.1)).fall hg hx.pos hu
  intro t h₁
  have hh:=aim hm (hx.pos.trans_le h₁.1) (h₁.2.trans hv.le)
  exact Wall.part ⟨hR (subset_closure hh),hb _ ⟨h₁.1,h₁.2.trans hv.le⟩⟩
end Chambers.Portico
