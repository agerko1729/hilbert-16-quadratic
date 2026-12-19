import AscendDuneKnobGrade261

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

namespace Stitch
open Ends (Border)
local notation "bp"=>Ascend.base
local notation "turn"=>Channel.turn
local notation "duration"=>Channel.duration
variable {i :ℝ}

namespace Knob
open scoped ContDiff
open FlatSheet (axis coords signs Mark)
open Shelf (grade label forcing)
variable (a:Mark p) (H:Signed (field (model p)) (vertex p)) {u:Point}
local notation "oP" => Joint.loc

variable {b δ:ℝ}{v w:Point}
def A (v:Point):=v.2.1
def L (p:Params) (v:Point):=label (fit p v.2)
def B (p:Params) (b:ℝ) (v:Point):=L p v-b*(A v-p.A)
structure Cone (p:Params) (b:ℝ) (u v:Point):Prop where
  low:A u≤A v
  high:L p u≤L p v
  step:B p b v≤B p b u
theorem Cone.refl (v:Point):Cone p b v v:=⟨le_rfl,le_rfl,le_rfl⟩
theorem Cone.trans (h:Cone p b u v) (hh:Cone p b v w):Cone p b u w:=
  ⟨h.low.trans hh.low,h.high.trans hh.high,hh.step.trans h.step⟩
theorem AC:Continuous A:=continuous_snd.fst
theorem LC (j:Pointed f p i) (h:A v≤2):ContinuousAt (L p) v:=
  (Ends.label_cont j.side j.high h).comp continuousAt_snd
theorem BC (j:Pointed f p i) (h:A v≤2):ContinuousAt (B p b) v:=
  (LC j h).sub (continuousAt_const.mul (AC.continuousAt.sub continuousAt_const))
structure NearBy (p:Params) (b:ℝ) (v:Point):Prop where
  small:A v<2
  tail:0<p.q*A v-p.k
  width:A v-p.A∈Icc (-b) b
  mark:B p b v∈Icc (label p-b) (label p+b)
theorem nearBy (j:Pointed f p i) (hb:0<b):∀ᶠu in 𝓝 (loc p 0),NearBy p b u:=by
  let z:=loc p 0
  have he:A z=p.A:=rfl
  have hL:L p z=label p:=rfl
  have hB:B p b z=label p:=by simp [B,hL,he]
  have hT:0<p.q*A z-p.k:=by
    have hl:=j.focus.low j.flat
    rw [Focused.u,div_lt_iff₀ (add_pos zero_lt_one j.side.pos)] at hl
    rw [he,Params.k];linarith only [hl]
  have hA:A z<2:=j.box.radius
  have ht:Continuous (fun u=>p.q*A u-p.k):=continuous_const.mul AC |>.sub continuous_const
  have hc:ContinuousAt (B p b) z:=BC j hA.le
  filter_upwards [AC.continuousAt.eventually_mem (Iio_mem_nhds hA),ht.continuousAt.eventually_mem (Ioi_mem_nhds hT),
    AC.continuousAt.eventually_mem (Ioo_mem_nhds (show p.A-b<A z by linarith) (show A z<p.A+b by linarith)),
    hc.eventually_mem (Ioo_mem_nhds (show label p-b<B p b z by linarith) (show B p b z<label p+b by linarith))]
    with u hu he hA hB
  exact ⟨hu,he,⟨by linarith only [hA.1],by linarith only [hA.2]⟩,Ioo_subset_Icc_self hB⟩

def Increasing (p:Params) (b:ℝ):=∀z∈Icc (label p-b) (label p+b),
    StrictMonoOn (fun t=>G₀ p ((z,b),t)) (Icc (-b) b)
theorem freeze (p:Params) (v:Point):forcing p (A v) (L p v)=v.2.2.1:=Shelf.label_force (fit p v.2)
theorem value (u:Point) (p:Params) (b:ℝ):G₀ p ((B p b u,b),A u-p.A)=grade (fit p u.2):=by
  simp only [G₀,B,add_sub_cancel,sub_add_cancel,freeze]
  rfl
theorem monotone (h:Increasing p b) (hu:NearBy p b u) (hv:NearBy p b v)
    (hh:Cone p b u v):grade (fit p u.2)≤grade (fit p v.2):=by
  have he:= (h _ hv.mark).monotoneOn hu.width hv.width (sub_le_sub_right hh.low _)
  rw [value] at he
  apply le_trans _ he
  rw [←value (b:=b)]
  simp only [G₀,add_sub_cancel]
  unfold Shelf.power Shelf.red forcing
  gcongr
  · exact hu.tail.le
  · exact (Shelf.scale_pos ..).le
  exact hh.step

end Knob

end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
