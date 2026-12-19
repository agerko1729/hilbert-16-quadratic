import AscendDuneSpurFloor261
import AscendDuneSpurRun261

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

variable {i l:ℝ}
namespace Wheel
open Spur.Frame (ray₀ rayD)
local notation "go" => Frame.ray

variable (k:Sheet a x l) {u:Point}

open Ends (Border)
variable {s : ℝ} (h:Border n f p m x i s)
def seq (r:ℕ):Point:=(h.r r,h.v r)
theorem near_seq:Tendsto (seq h) atTop (𝓝 (loc p x)):=h.ray_lim.prodMk_nhds h.field_lim
theorem pick (j:Tip p m x):∀ᶠr in atTop,shares k n f (seq h r) ∧ i*k.turn (seq h r)<0:=by
  have hv:=near_seq h
  filter_upwards [h.marks a,hv.eventually k.start,hv.eventually (j.reg a.thread).eventually_analyticAt] with r hm he hD
  let z:=seq h r
  have hM:a.thread.mark z.2=h.z r:=hm
  have hS:(fun t=>a.thread.val (t,z.2))=Δ (fit p (h.v r)) (h.z r):=by
    change Δ (fit p z.2) (a.thread.mark z.2)=_
    rw [hM];rfl
  have hK:=h.data r
  have hv:a.thread.val z=0:=by
    have hw:=congrFun hS (h.r r)
    exact hw.trans (sub_eq_zero.mpr hK.edge.fix)
  have hZ:slope a.thread.val z=0:=by rw [←slopeD (z:=z) hD.differentiableAt,hS];exact hK.flat
  obtain ⟨hX,hY⟩:=he hv hZ
  have hz:k.pass z=z:=by simp [Frame.pass,z,hX,hY]
  change shares k n f z ∧ i*k.turn z<0
  unfold shares paramP center Frame.turn
  rw [hz,hM,←curveD (z:=z) hD,hS]
  exact ⟨hK,h.kind r⟩

theorem turn_reg (j:Tip p m x):AnalyticAt ℝ k.turn (loc p x):=
  (Motion.col_reg (Motion.col_reg (j.reg _) _) _).comp_of_eq k.smooth (same k j)
theorem shifts (t:ℝ):Tendsto (fun r=>go (seq h r) t) atTop (𝓝 (go (loc p x) t)):=by
  have hc:Continuous (fun u:Point=>go u t):=by unfold Frame.ray;fun_prop
  exact hc.continuousAt.tendsto.comp (near_seq h)
theorem reach (j:Tip p m x) (hl:0<l∨sunken p≤p.e) (hh:∀ᶠu in 𝓝 (loc p x),Ok k i u):
    ∃T>0, ∃v:Point,shares k n f v ∧ i*k.turn v<0 ∧ (∀t∈Icc 0 T,Ok k i (go v t)) ∧
       k.turn (go v T)<0 ∧ p.A<(paramP k (go v T)).A ∧ h.E<Shelf.label (paramP k (go v T)):=by
  let L:=fun u=>Shelf.label (paramP k u)
  let H:=fun u=>(paramP k u).A
  have hx:∀ᶠu in 𝓝 (loc p x),ContinuousAt H u ∧ ContinuousAt L u:=by
    have hf:=tends k j
    filter_upwards [k.smooth.eventually_analyticAt,hf.snd_nhds.fst_nhds.eventually (Iio_mem_nhds h.box.radius)]
      with u hu he
    exact ⟨hu.continuousAt.snd.fst,(Ends.label_cont h.side h.high he.le).comp (f:=fun v=>(k.pass v).2) (x:=u) hu.continuousAt.snd⟩
  have he:k.x (loc p x)=0:=(k.start.self_of_nhds (j.value _) (j.one _)).1
  have hd:∀ᶠu in 𝓝 (loc p x),0<k.x u→h.E<lifted p l (k.x u):=by
    have hT:=above_floor h.side (Ends.room_high h.side h.high h.box.radius.le) h.floor (hl.imp_right h.both)
    have hs:=k.x_reg.continuousAt.tendsto
    rw [he] at hs
    exact hs.eventually hT
  obtain ⟨T,hT,hW⟩:=duration (hh.and (hx.and (hd.and (turn_reg k j).eventually_analyticAt)))
  have h₀:=hW.self_of_nhds
  obtain ⟨hX,hJ⟩:=elevation k j hT (fun t ht=>(h₀ t ht).1.1)
  obtain ⟨_,⟨ha,hb⟩,hc,hr⟩:=h₀ T ⟨hT.le,le_rfl⟩
  have hA:p.A<H (go (loc p x) T):=by unfold H;rw [height];exact lt_add_of_pos_right _ (mul_pos hX j.grow)
  have hE:h.E<L (go (loc p x) T):=by unfold L;rw [floor_eq];exact hc hX
  have hv:=shifts h T
  have hP:=hv.eventually ((hr.continuousAt.eventually_mem (Iio_mem_nhds hJ)).and
      ((ha.eventually_mem (Ioi_mem_nhds hA)).and (hb.eventually_mem (Ioi_mem_nhds hE))))
  obtain ⟨r,⟨hr,hw⟩,hp,hS⟩:=((pick k h j).and (((near_seq h).eventually hW).and hP)).exists
  exact ⟨T,hT,seq h r,hr,hw,fun t ht=>(hp _ ht).1,hS⟩
end Wheel

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
