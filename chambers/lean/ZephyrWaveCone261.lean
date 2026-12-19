import ZephyrWaveCuts261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

open FourCycles (Params)
open Bautin (model)
open Skies.Median (Access)
variable {c : Params} {z : Plane} 
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p:Params} {s w:ℝ}

namespace Tidepool
open Stream (P)
open Stream.Rill
open Arch.Arc.Loom (Scene)
open Slope (Peak)
open Slope.Ridge (pay)
variable {u d:Base} {t e T:ℝ} {i:Plane}
def amp (p:Params) (d:Base):=d.1/(-Stream.Rill.swing p)
def level (p:Params) (d:Base):= -(d.2.1/amp p d)-Stream.Rill.drift p (Stream.Rill.total p)
def Inside (p:Params) (d:Base):=0<amp p d ∧ level p d∈Ioo 0 (Slope.price p)
theorem Inside.expose (h:Inside p d) (hn:Stream.Rill.swing p≠0):
    ∃a s t:ℝ,0<a∧s∈Ioo 0 (Slope.price p)∧d=a • Dike.flow p s t:=by
  let r:=amp p d
  have hr:r≠0:=h.1.ne'
  let s:=level p d
  let t:=d.2.2/r+Stream.Rill.climb p-p.A*s
  refine ⟨r,s,t,h.1,h.2,?_⟩
  apply Prod.ext
  · change d.1=r*(-Stream.Rill.swing p)
    exact (div_mul_cancel₀ _ (neg_ne_zero.mpr hn)).symm
  apply Prod.ext
  · change d.2.1=r*(-(Stream.Rill.drift p (Stream.Rill.total p)+(-(d.2.1/r)-Stream.Rill.drift p (Stream.Rill.total p))))
    field_simp;ring
  change d.2.2=r*(-(Stream.Rill.climb p-p.A*s+ -t))
  unfold t;field_simp;ring
theorem inside (w:Peak p) (a:Scene p m) (hs:s∈Ioo 0 (Slope.price p)):Inside p (go a x s):=by
  have hh:=go_pos (x:=x) a w s
  have he:amp p (go a x s)=1:=div_self hh.ne'
  unfold Inside level
  rw [he,div_one]
  change 0<(1:ℝ)∧ -(-(Stream.Rill.drift p (Stream.Rill.total p)+s))-Stream.Rill.drift p (Stream.Rill.total p)∈Ioo 0 _
  simpa using hs
theorem Inside.near (h:Inside p d) (w:Peak p) (hg:Stream.Rill.swing p≠0):
    ∀ᶠv:Base×Base in 𝓝 (Stream.Rill.read p,d),Inside (Stream.Rill.body p v.1) v.2:=by
  let z:Base×Base:=(Stream.Rill.read p,d)
  let b:=fun t:Base×Base=>Stream.Rill.body p t.1
  have he:b z=p:=body_read w.toSun
  have ha:0<z.1.1:=w.pos
  have hq:=w.left
  have hp:=w.charge_pos
  have hj:ContinuousAt (fun v=>Slope.price (b v)) z:=by
    have ht:0<Slope.d₂ (b z):=by rwa [he]
    have ht':ContinuousAt (fun v=>Slope.d₂ (b v)) z:=by
      simp only [Slope.d₂,Slope.u₁,Slope.w₁,Slope.z₁,Slope.v₁,Bautin.Sky.dip,Bautin.Sky.g,Params.k,Params.t,b,Stream.Rill.body,Stream.Rill.frame,Shelf.form]
      fun_prop (disch:=positivity)
    unfold Slope.price
    apply ContinuousAt.mul _ (ContinuousAt.div _ ht' ht.ne')
    · simp only [Variation.κ,Params.R,Params.xNull_eq,Params.t,b,Stream.Rill.body,Stream.Rill.frame,Shelf.form];fun_prop (disch:=positivity)
    simp only [Slope.c₁,Slope.z₁,Params.k,b,Stream.Rill.body,Stream.Rill.frame,Shelf.form];fun_prop (disch:=positivity)
  have hB:ContinuousAt (fun v=>amp (b v) v.2) z:=by
    unfold amp
    apply ContinuousAt.div continuousAt_snd.fst _ (by rw [he];exact neg_ne_zero.mpr hg)
    simp only [Stream.Rill.swing,Params.k,b,Stream.Rill.body,Stream.Rill.frame,Shelf.form];fun_prop (disch:=positivity)
  have hi:Inside (b z) z.2:=by rw [he];exact h
  have hS:ContinuousAt (fun v=>level (b v) v.2) z:=by
    apply ((continuousAt_snd.snd.fst.div hB hi.1.ne').neg).sub
    have hk:=w.k_pos
    simp only [Stream.Rill.drift,Stream.Rill.total,Params.k,Params.θ,Params.α,Params.β,Params.R,Params.xNull_eq,Params.t,b,Stream.Rill.body,Stream.Rill.frame,Shelf.form];fun_prop (disch:=positivity)
  exact (hB.eventually_const_lt hi.1).and ((hS.eventually_const_lt hi.2.1).and (hS.eventually_lt hj hi.2.2))
end Tidepool

end Zephyr
end Chambers.Ascend.Dune
