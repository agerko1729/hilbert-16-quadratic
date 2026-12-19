import ZephyrCliffFlux261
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
open Skies.Median.Haven.Hazel (pushes bare)
local notation "DataV" => Skies.Median.Haven.Hazel.Data
open Course (Lift)
open Plateau (Permit Head)
variable {k:Base}

structure Direction (p:Params) (k:Base):Prop where
  permit:Permit (test k (codeP p))
  slope:flux p k<0
  sink:0<k.2.2
theorem select (h:Air p) (w:Head p):∃k,Direction p k:=by
  have hc:Continuous (fun t=>plan p t 0):=by unfold plan;fun_prop
  have hs:=(((flux_reg p).comp hc).continuousAt.eventually_lt_const (flux_zero w))
  obtain ⟨t,ht,hv⟩:=((show ∀ᶠt in 𝓝[<] (0:ℝ),t<0 from self_mem_nhdsWithin).and (hs.filter_mono nhdsWithin_le_nhds)).exists
  have hu:=permit w h ht
  have hc:Continuous (fun s=>plan p t s):=by unfold plan;fun_prop
  have hh:Continuous (fun s=>test (plan p t s) (codeP p)):=test_reg.comp (hc.prodMk continuous_const)
  have hj:=((flux_reg p).comp hc).continuousAt.eventually_lt_const (show flux p (plan p t 0)<0 from hv)
  obtain ⟨s,hs,hu,hv⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin).and
    (((hh.continuousAt.eventually hu.near).and hj).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨plan p t s,hu,hv,hs⟩
theorem Direction.wins (hk:Direction p k) (h:Air p) (w:Basin.Mark p) (hz:Ascend.score p=0):
    ∀ᶠt in 𝓝[>] (0:ℝ),alt (path k (codeP p) t)<0:=by
  have hh:alt (path k (codeP p) 0)=0:=by
    rw [start]
    have he:=scoreH (v:=codeP p) (by simpa using h.toSun)
    change Ascend.score (param (codeP p))=alt (codeP p) at he
    rw [←he,Shelf.recover,hz]
  have hh' := (flux_deriv h w k).neg
  have hu:=Basin.Vale.after_rise (f:=fun t=> -(alt (path k (codeP p) t))) (r:=0) (neg_eq_zero.mpr hh) (hh'.deriv.trans_gt (neg_pos.mpr hk.slope))
  exact hu.mono fun _ h=>neg_pos.mp h
end Chambers.Ascend.Dune.Zephyr.Cliff