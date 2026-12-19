import AscendDuneLoomLine261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c:Params} {z:Plane} {b:Bool} {x y : ℝ}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
local notation "Δ" => Duets.D
namespace Arch
open Bautin.Sky (g off dip railA railB bendK res)
open Bautin.Sky.Pull (Rm Ry RV QV Qy Q_D R_D)
open Bautin.Sky.Press (V factor G K H Hm Hy shape tilt)
open FourCycles.Variation (κ b₀ lam)
open Dune.Stream (lo hi)
variable {p:Params} {s t:ℝ}

open FourCycles (Params)
open Channel (Drag Hitch)
open Bautin.Sky (Mismatch)
variable {v:Shelf.Site}

open FourCycles.One (largeRadius index)
variable {a b:ℝ}

open Dune.Course (Lift Track pace power coeff transport)
variable {g:ℝ→Params} {speed:ℝ→ℝ} {d:ℝ→Base}

open Shelf (room)
local notation "idx"=>FourCycles.One.index
variable {k T : ℝ}

namespace Arc
open FourCycles Confinement Restoration One.Stable
open Load (Thread)
variable {b:Positive.Profile} {E:ℝ}

open FourCycles.Variation (κ)
open Motion (col Q)
open Joint (loc)

namespace Loom
open Knit (Key put key)
variable {u w:Shelf.Site} {D:Shelf.Site→ℝ}

structure Window (n:ℕ) (b:Bool) (f:Coeff) (D:Shelf.Site→ℝ) (u:Shelf.Site):Prop where
  seen:Touch n b f u
  zero:D u=0
  smooth:AnalyticAt ℝ D u
  axis:deriv (D ∘ vertical u) 0≠0
  valid:∀ᶠw in 𝓝 u,(D w=0→¬Rig n b (param w)) ∧
    (D w≠0→Touch n b f w→Rig n b (param w))

def path (u w:Shelf.Site) (t:ℝ):Shelf.Site:=(1-t) • u+t • w
@[simp] theorem path₀ (u w:Shelf.Site):path u w 0=u:=by simp [path]
@[simp] theorem path₁ (u w:Shelf.Site):path u w 1=w:=by simp [path]
theorem path_reg (u w:Shelf.Site):Continuous (path u w):=by unfold path;fun_prop
variable {b:Bool} {S:Set Shelf.Site}
theorem slide (h:Road D u) (hC:Convex ℝ S)
    (hT:∀v∈S,ContinuousAt h.inv v ∧ (v.2.2.2≠0→Touch n b f (h.inv v)→Rig n b (param (h.inv v))))
    {a z:Shelf.Site} (ha:a∈S) (hz:z∈S) (ht:a.2.2.2≠0) (he:z.2.2.2=0)
    (hh:Stays n b f (param (h.inv a))):Touch n b f (h.inv z):=by
  let g:=h.inv ∘ path a z
  have hp {t:ℝ} (ht:t∈Icc 0 1):path a z t∈S:=hC ha hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hr:∀t∈Icc 0 1,ContinuousAt g t:=fun _ ht=>(hT _ (hp ht)).1.comp (path_reg _ _).continuousAt
  have h₀:Stays n b f (param (g 0)):=by simpa [g] using hh
  have h₁:Touch n b f (g 1):=by
    apply touch_end zero_lt_one h₀ hr
    intro t ht'
    apply (hT _ (hp (Ioo_subset_Icc_self ht'))).2
    change (1-t)*a.2.2.2+t*z.2.2.2≠0
    rw [he,mul_zero,add_zero]
    exact mul_ne_zero (sub_pos.mpr ht'.2).ne' ht
  simpa [g] using h₁

theorem Window.walk (h:Window n b f D u):∀ᶠv in 𝓝 u,D v=0→Touch n b f v:=by
  obtain ⟨r⟩:=road h.smooth h.axis
  let w:=route D u
  have hv:Tendsto r.inv (𝓝 w) (𝓝 u):=by simpa only [r.origin] using r.smooth.continuousAt.tendsto
  have hk:∀ᶠz in 𝓝 w,ContinuousAt r.inv z ∧ (z.2.2.2≠0→Touch n b f (r.inv z)→Rig n b (param (r.inv z))):=by
    filter_upwards [r.smooth.eventually_analyticAt,hv.eventually h.valid,r.value] with z hs ht he
    exact ⟨hs.continuousAt,fun hh=>ht.2 (he.trans_ne hh)⟩
  obtain ⟨R,hR,hK⟩:=Metric.mem_nhds_iff.mp hk
  have hr:∀ᶠv in 𝓝 u,route D v∈Metric.ball w R∧r.inv (route D v)=v:=
    ((route_reg h.smooth).continuousAt.eventually_mem (Metric.ball_mem_nhds w hR)).and r.same
  obtain ⟨a,ha,⟨ha₀,ha₁⟩,ht,_⟩:=(h.seen.and_eventually (hr.and h.valid)).exists
  have hN:D a≠0:=fun hh=>ht hh ha.1
  filter_upwards [hr] with z hz he
  rw [←hz.2]
  exact slide r (convex_ball _ _) (fun _ h=>hK h) ha₀ hz.1 hN he (by rwa [ha₁])
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
