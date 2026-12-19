import ZephyrCliffRaise261
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Ascend.Dune.Zephyr.Cliff
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight Tent Mismatch)
local notation "ChartZ" => Shelf.Site
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
local notation "Δ" => Duets.D
variable {p c:Params} {f:Coeff} {m z:Plane} {x y t L s:ℝ} {v:ChartZ}

def Clear (v:ChartZ):=∀y∈Icc v.2.2.2 0,Open (param (raiseH v y))
theorem available (h:Open (param v)) (he:v.2.2.2=0):∀ᶠw in 𝓝 v,Clear w:=by
  have hv:raiseH v 0=v:=by rw [←he];rfl
  have hc:ContinuousAt (fun q:ChartZ×ℝ=>raiseH q.1 q.2) (v,0):=by unfold raiseH;fun_prop
  have hr:∀ᶠq:ChartZ×ℝ in 𝓝 (v,0),Open (param (raiseH q.1 q.2)):=hc.eventually (hv ▸ h.near)
  obtain ⟨T,hT,S,hS,hk⟩:=mem_nhds_prod_iff.mp hr
  obtain ⟨a,b,hab,hh⟩:=mem_nhds_iff_exists_Ioo_subset.mp hS
  filter_upwards [hT,continuousAt_snd.snd.snd.eventually_const_lt (hab.1.trans_eq he.symm)] with w hw ha y hy
  exact hk (show (w,y)∈T×ˢ S from ⟨hw,hh ⟨ha.trans_le hy.1,hy.2.trans_lt hab.2⟩⟩)
theorem Clear.done (h:Clear v) (hu:Stays 1 true f (param v)) (hg:Ascend.score (param v)<0):Home f:=by
  have ht:v.2.2.2<0:=hu.1.height
  have he:raiseH v v.2.2.2=v:=rfl
  have hv:Open (param v):=h _ (left_mem_Icc.mpr ht.le)
  have hk:=h _ (right_mem_Icc.mpr ht.le)
  have ha:Air (param (raiseH v 0)):=by
    refine ⟨hk.toGood,hk.angle,?_⟩
    unfold Params.α;rw [height_eq hk.range,Shelf.height_form];simp [raiseH]
  apply arrive (he.symm ▸ hu) (raise_cont v) ht _ ha (raise_prior hk.toGood)
  intro r hr
  have hR:=h _ (Ioo_subset_Icc_self hr)
  exact ⟨hR.ready hr.2 ((lower_score hv hR.toSun hr.1.le).trans_lt hg),raise_prior hR.toGood⟩
end Chambers.Ascend.Dune.Zephyr.Cliff