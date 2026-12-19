import ZephyrCliffOpen261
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

def Positive (p:Params):=∀m,0<m.2→p.field.eval m=0→AllHigh p m
structure Ready (v:ChartZ):Prop extends Open (param v) where
  height:v.2.2.2<0
  high:Positive (param v)
theorem Ready.rig (h:Ready v) (hc:Touch 1 true f v) (hn:¬Nonempty (Flight (param v))):Rig 1 true (param v):=by
  obtain ⟨m,hm,hp⟩:=h.toSun.forward
  have hh:(param v).field.trace m<0:=h.toGood.heat (b:=true) hp hm (by rw [height_eq h.range,Shelf.height_form];exact h.height)
  have ha:=h.toOpen.alpha h.height.le
  have hu:Top (param v):=Equal.top h.toSun h.away h.pure (rear h.toSun h.toOpen ha)
  apply h.toGood.known hp hm hc.rig _ hh
  exact h.toGood.regular hp hm hh.ne (h.toOpen.calm ha hn) (fun _ hx=>(h.high m hp hm hx).ne') hu.lower
theorem Open.ready (h:Open (param v)) (hv:v.2.2.2<0) (hs:Ascend.score (param v)<0):Ready v:=by
  refine ⟨h,hv,fun m hm hz=>?_⟩
  apply (show Safe (param v) from .inr (.inr hs)).high h.toGood h.angle
  exact h.toGood.heat (b:=true) hm hz (by rw [height_eq h.range,Shelf.height_form];exact hv)

variable {g:ℝ→ChartZ}
def Prior (g:ℝ→ChartZ) (t:ℝ):=(∀ᶠs in 𝓝[<] t,Rig 1 true (param (g s))) → ¬Nonempty (Flight (param (g t)))
theorem travel (h:Stays 1 true f (param (g s))) (hc:Continuous g)
    (hr:∀r∈Ioc s t,Ready (g r)∧Prior g r):∀r∈Icc s t,Stays 1 true f (param (g r)):=by
  apply Duets.forever (Q:=fun r=>Stays 1 true f (param (g r))) h
  · exact fun _ _ hh=>(hc.continuousAt.eventually hh.near).mono fun _ hh _=>hh
  intro r hu hh
  have hv:=attached_left hu.1 hc.continuousAt hh
  obtain ⟨hk,hp⟩:=hr _ hu
  apply Stays.limit _ hv
  apply hk.rig hv
  apply hp
  filter_upwards [Ioo_mem_nhdsLT hu.1] with u hu using (hh _ ⟨hu.1.le,hu.2⟩).1
theorem arrive (h:Stays 1 true f (param (g s))) (hc:Continuous g) (hst:s<t)
    (hr:∀r∈Ioo s t,Ready (g r)∧Prior g r) (ha:Air (param (g t))) (hn:Prior g t):Home f:=by
  have hh:∀r∈Ico s t,Stays 1 true f (param (g r)):=by
    intro r hu
    exact travel h hc (fun y hy=>hr _ ⟨hy.1,hy.2.trans_lt hu.2⟩) r ⟨hu.1,le_rfl⟩
  have hv:=attached_left hst hc.continuousAt hh
  apply Cove.home ha _ (by simpa using hv)
  apply ha.clear
  apply hn
  filter_upwards [Ioo_mem_nhdsLT hst] with u hu using (hh _ ⟨hu.1.le,hu.2⟩).1
end Chambers.Ascend.Dune.Zephyr.Cliff