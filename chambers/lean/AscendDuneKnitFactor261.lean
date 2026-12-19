import AscendDuneLinenEnd261
import AscendEachJet261
import AscendFlatMargin261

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

namespace Knit
open FourCycles.Confinement (Signed HasRay)
open RootsChart (cut Smooth coeff)
open FlatSheet (divided)
variable {L R:ℝ}

abbrev Key:=Plane×Plane
def stem (p:Params):Key:=((p.q,p.C),p.A,p.e)
def put (z:Key) (h:ℝ):Shelf.Site:=(z.1,z.2.1,z.2.2,h)
def key (v:Shelf.Site):Key:=(v.1,v.2.1,v.2.2.1)
def tilt (z:Key) (t:ℝ):Key:=(z.1,z.2.1,z.2.2+t)
@[simp] theorem tilt_zero (z:Key):tilt z 0=z:=by simp [tilt]
@[simp] theorem key_code (p:Params):key (codeP p)=stem p:=rfl
@[simp] theorem put_key (v:Shelf.Site):put (key v) v.2.2.2=v:=rfl
@[simp] theorem put_stem (h:Rest p):put (stem p) 0=codeP p:=by rw [←h.level];rfl
def stand (p:Params) (t:ℝ):=param (put (tilt (stem p) t) 0)
theorem stand_zero (h:Rest p):stand p 0=p:=by simp [stand,put_stem h]
theorem stand_eq (h:Rest p) (t:ℝ):stand p t=point p p.A (p.β-t):=by
  unfold stand point
  have he:=congrArg (fun u:Shelf.Site=>u.2.2.1) (Arch.origin h)
  dsimp [chart,Shelf.code] at he
  congr 1
  simp only [put,tilt,stem,chart]
  rw [←he];ring_nf
theorem stand_score (h:Rest p) (t:ℝ):Ascend.score (stand p t)=Ascend.score p-(p.q*p.A-p.k)*t:=by
  rw [stand_eq h]
  unfold Ascend.score;rw [(zeros h.toSun h.pos).2]
  change (p.q*p.A-p.k)*(p.β-t)+p.k*(1+p.A)^2*p.θ=_
  ring
abbrev Vars := (Key × ℝ) × ℝ
def origin (z : Key) : Vars := ((z,0),0)
def F₀ (F : Vars → ℝ) (v : Key × ℝ) := F (v,0)
def W (F : Vars → ℝ) := cut (cut (F₀ F) (fun _ => 0)) (fun _ => 0)
def M (F : Vars → ℝ) := cut F (fun _ => 0)
def D (F : Vars → ℝ) (v : Vars) := W F v.1/M F v

variable {x : Key} {F : Vars → ℝ}

theorem W_coeff (a : Key) (F : Vars → ℝ) :
    W F (a,0)=RootsChart.coeff 2 (fun r => F ((a,r),0)) := rfl

theorem factor (h : ∀ᶠ a in 𝓝 x, ∀ i<2, RootsChart.coeff i (fun r => F ((a,r),0))=0) :
    ∀ᶠ z in 𝓝 (origin x), F z=z.2*M F z+z.1.2^2*W F z.1 := by
  filter_upwards [((continuousAt_fst (p:=origin x)).fst).eventually h] with z hz
  obtain ⟨⟨a,r⟩,d⟩ := z
  have h₀ : F₀ F (a,0)=0 := hz 0 (by decide)
  have h₁ : cut (F₀ F) (fun _ => 0) (a,0)=0 := hz 1 (by decide)
  have hm := divided F (a,r) d
  have he := divided (F₀ F) a r
  have hf := divided (cut (F₀ F) (fun _ => 0)) a r
  rw [hf,h₁,h₀] at he
  change F ((a,r),d)=d*M F ((a,r),d)+r^2*W F (a,r)
  change F ((a,r),d)=F₀ F (a,r)+d*M F ((a,r),d) at hm
  rw [hm,he]
  unfold W;ring

theorem W_smooth (h : Smooth F (origin x)) : Smooth (W F) (x,0) := by
  have hz : Smooth (fun _ : Key => (0:ℝ)) x := fun n => contDiffAt_const
  have hf : Smooth (F₀ F) (x,0) := fun n =>
    (h n).comp (x,0) (contDiffAt_id.prodMk contDiffAt_const)
  exact RootsChart.cut_smooth (RootsChart.cut_smooth hf hz rfl) hz rfl

theorem M_smooth (h : Smooth F (origin x)) : Smooth (M F) (origin x) :=
  RootsChart.cut_smooth h (fun _ => contDiffAt_const) rfl


end Knit
end Arch

end Chambers.Ascend.Dune
