import AscendDuneSpurPath261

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

namespace Spur
open scoped ContDiff
local notation "bp"=>Ascend.base
variable {a:Scene p m}
local notation "atp"=>Joint.loc

namespace Close
open Motion (Fix)
variable {y L R :ℝ} {D G:ℝ→ℝ}

variable {k:Slide a x} {v:Pair}
namespace Course
variable (h:Course (f:=f) k L R T v) (hv:Soft (disc a v.1) L R v.2)
include h hv
theorem forward (hr:Stays 1 false f (param v.1)) (hT:0<T):Stays 1 false f (param (roadP k (v,T))):=by
  apply follow (g:=fun t=>roadP k (v,t)) (s:=0) (t:=T) _ _ _ T ⟨hT.le,le_rfl⟩
  · simpa [h.home]
  · exact fun t ht=>(h.smooth t ht).comp (continuousAt_const.prodMk continuousAt_id)
  exact h.moves hv
theorem back (hr:Stays 1 false f (param (roadP k (v,T)))) (hT:0<T):Touch 1 false f v.1:=by
  let g:=fun t=>roadP k (v,T-t)
  have he:Touch 1 false f (g T):=by
    apply touch_end hT (by simpa [g])
    · intro t ht
      have hp:T-t∈Icc 0 T:=⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
      exact (h.smooth _ hp).comp (f:=fun t=>(v,T-t)) (x:=t) (continuousAt_const.prodMk (continuousAt_const.sub continuousAt_id))
    exact fun _ ht=>h.moves hv _ ⟨sub_pos.mpr ht.2,sub_le_self _ ht.1.le⟩
  simpa [g,h.home] using he
end Course

theorem adheres (j:Tip p m x) (hs:Still p m) (hg:Top p) (ht:Touch 1 false f (codeP p)):
    ∀ᶠv in 𝓝 (codeP p),∀m y,Bend (param v) m y→ iteratedDeriv 2 (Δ (param v) m) y<0→Jointly 1 f (param v) m y:=by
  obtain ⟨a⟩:=j.spot
  obtain ⟨k⟩:=exists_slide j a
  obtain ⟨L,R,T,hx,hT,hD,hW⟩:=course (f:=f) k j hs hg
  let z:=pivot p x
  let y:=roadP k (z,T)
  have hA:=hD.self_of_nhds
  have hB:Course (f:=f) k L R T z:=hW.self_of_nhds
  have hc:ContinuousAt (fun v=>roadP k (v,T)) z:=(hB.smooth _ ⟨hT.le,le_rfl⟩).comp
    (f:=fun v=>(v,T)) (x:=z) (continuousAt_id.prodMk continuousAt_const)
  have hC {Q:Pair→Prop} (h:∀ᶠv in 𝓝 z,Q v):∀ᶠu in 𝓝 (codeP p),∀r,Soft (disc a u) L R r→Q (u,r):=by
    have hu:=a.robust (Q:=Q) hs j.hot.ne' (fun t he=>by rw [only j he];exact h)
    filter_upwards [hu,hD] with w hw hD r hr
    exact hw r (hD.cross hr.mid hr.hit)
  have hy:Touch 1 false f y:=by
    intro hn
    obtain ⟨u,hu,hd,hK⟩:=(ht.and_eventually (hD.and (hC (hW.and (hc.eventually hn))))).exists
    obtain ⟨r,hr⟩:=hd.seeds hu.1
    obtain ⟨hh,hN⟩:=hK r hr
    exact hN (hh.forward hr hu hT)
  have he:disc a (codeP p)=Δ p m:=by simp [disc,a.point]
  have hv:Soft (disc a (codeP p)) L R x:=by
    apply sole (fun t ht=>(hA.analytic _ ht).continuousAt.continuousWithinAt) hA.inside hA.outside hx
    · rw [he];exact sub_eq_zero.mpr j.edge.fix
    · rw [he,j.flat]
    exact fun t ht he=>only j (by simpa [a.point] using hA.cross ht he)
  have hV:Stays 1 false f (param y):=Stays.limit (hB.moves hv T ⟨hT,le_rfl⟩ hy) hy
  filter_upwards [hC (hW.and (hc.eventually hV.near)),hD] with v hv hD m y hm hy
  obtain ⟨r,hr⟩:=hD.bend hm hy
  obtain ⟨hK,hP⟩:=hv r hr
  exact ⟨hm,hD.safe,by rw [Shelf.record];exact hK.back hr hP hT⟩

end Close

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
