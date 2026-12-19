import AscendDuneLoomDecode261
import AscendDuneLoomRide261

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

namespace Ends
open FourCycles.Saddle
open ChamberFlightConvergence (Shrinks Returns)
open ChamberFlightRadius (euclid)
variable {q:ℕ→Params} {z:ℕ→Plane} {v:ℕ→Base} {r:ℕ→ℝ}

local notation "bp"=>Ascend.base
open Shelf (forcing label)
variable {w:Base} {i:ℝ}

variable {j:ℝ}

def sheet (n:ℕ) (f:Coeff) (p:Params) (E i:ℝ):Set Base:=
  {u|E≤label (fit p u) ∧ ∃m x,Jointly n f (fit p u) m x ∧ Right (fit p u) m x i}
theorem sub :sheet n f p E i⊆Cover p E:=by
  rintro u ⟨h,m,x,hh,_⟩;exact ⟨hh.side.pos,h,hh.beta.le,m,x,hh.toRed⟩

structure Border (n:ℕ) (f:Coeff) (p:Params) (m:Plane) (x i j:ℝ) where
  B:Positive.Profile
  box:FullBox p B
  side:LargerSide p
  high:1/3<p.q
  short:Short p
  zero:p.field.eval m=0
  above:p.A≤m.2
  touch:Touch n false f (codeP p)
  E:ℝ
  floor:E≤label p
  both:sunken p≤p.e→E<label p
  max:∀v∈sheet n f p E i,j*v.1≤j*p.A
  v:ℕ→Base
  z:ℕ→Plane
  r:ℕ→ℝ
  field_lim:Tendsto v atTop (𝓝 (bp p))
  mark_lim:Tendsto z atTop (𝓝 m)
  ray_lim:Tendsto r atTop (𝓝 x)
  data:∀k,Jointly n f (fit p (v k)) (z k) (r k)
  kind:∀k,Right (fit p (v k)) (z k) (r k) i
  label_lim:∀k,E≤label (fit p (v k))
  limit:(x=0 ∧ p.field.trace m=0) ∨ Cross p m x

theorem maximum (h:Jointly n f p m x) (hw:Right p m x i) (j:ℝ):
    ∃q a r,Nonempty (Border n f q a r i j):=by
  have hd:=h.toRed.high h.side h.beta.le
  obtain ⟨b,hB⟩:=h.toRed.box h.side h.beta.le
  obtain ⟨E,hE,hf⟩:=floor_exists h.side hd
  let U:=sheet n f p E i
  have hsub:closure U⊆closure (Cover p E):=closure_mono sub
  have hU:= (compact h.side hd).of_isClosed_subset isClosed_closure hsub
  have hP:bp p∈U:=⟨hE.le,m,x,h,hw⟩
  have ht:Continuous (fun v:Base=>j*v.1):=by fun_prop
  obtain ⟨w,hw,hmax⟩:=hU.exists_isMaxOn ⟨bp p,subset_closure hP⟩ ht.continuousOn
  obtain ⟨b,hb⟩:=decode h.side hd hB (hsub hw)
  let q:=fit p w
  have ha:0<w.1:=hb.basic.1
  have hg:LargerSide q:=larger_fit h.side ha
  obtain ⟨v,hv,ht⟩:=mem_closure_iff_seq_limit.mp hw
  choose z r hz hr using fun t=>(hv t).2
  obtain ⟨a,φ,hφ,hZ⟩:=mark_subseq ht hg.infinity (fun n=>(hz n).edge.zero)
  have hV:Tendsto (v ∘ φ) atTop (𝓝 (bp q)):=ht.comp hφ.tendsto_atTop
  obtain ⟨hl,hz',hy,_⟩:=projection (r:=r ∘ φ) hb hg hV hZ
    (fun n=>(hz (φ n)).side) (fun n=>(hz (φ n)).beta.le) (fun n=>(hz (φ n)).toRed)
  have hC:ChamberPeriodicLimit.converges (fun n=>(fit q (v (φ n))).field) q.field:=by
    simpa only [ChamberPeriodicLimit.converges,Function.comp_def,original] using (fit_reg q).continuous.continuousAt.tendsto.comp hV
  obtain ⟨ψ,hψ,x,hX,hL⟩:=radius (r:=r ∘ φ) (q:=fun n=>fit q (v (φ n)))
    (fun n=>(hz (φ n)).toRed) hb hg hl hz' hy hZ hC
  have hR:w.1≤2:=hb.radius.le
  have hU:E≤label q:=ge_of_tendsto ((label_cont h.side hd hR).tendsto.comp ht) (Eventually.of_forall (fun n=>(hv n).1))
  have hf':Touch n false f (codeP q):=(touch_closed n false f).mem_of_tendsto
    ((map_reg p w).continuousAt.tendsto.comp ht) (Eventually.of_forall (fun k=>(hz k).touch))
  exact ⟨q,a,x,⟨⟨b,hb,hg,hd,hl,hz',hy,hf',E,hU,hf w ha.le hR,fun v hv=>hmax (subset_closure hv),
    _,_,_,hV.comp hψ.tendsto_atTop,hZ.comp hψ.tendsto_atTop,hX,fun t=>hz (φ (ψ t)),fun t=>hr (φ (ψ t)),
    fun t=>(hv (φ (ψ t))).1,hL⟩⟩⟩
end Ends
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
