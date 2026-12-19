import AscendDuneSpurStem261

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

variable (j:Tip p m x) (k:Thread p m)
def tiltD (p:Params) (b:ℝ):Point:=Joint.pure p+b • shear
def earns (D:Point→ℝ) (p:Params) (x b:ℝ):ℝ:=b₀ p-col D (tiltD p b) (loc p x)/col D bias (loc p x)
def Free (D:Point→ℝ) (p:Params) (x b:ℝ):=0<Joint.diffAt p D (tiltD p b) x
namespace Tip
include j
theorem wiggle:∀ᶠb in 𝓝 (0:ℝ),Free k.val p x b:=by
  have hu:Continuous (fun b=>Joint.diffAt p k.val (tiltD p b) x):=by
    unfold Joint.diffAt tiltD col Motion.Q;fun_prop
  have hv:Free k.val p x 0:=by simpa [Free,tiltD] using j.improve k
  exact hu.continuousAt.eventually_mem (Ioi_mem_nhds hv)

theorem split (u:Flight p.flipped):∃B, -κ p*p.q^2 < p.A*B ∧ earns k.val p x B=0 ∧ Free k.val p x B:=by
  have hs:slice (k.val ∘ Joint.chart p) 0=Δ p m:=by
    funext t;change k.val (Joint.chart p (t,0))=_
    rw [Joint.chart_zero,loc,k.here]
  have he:deriv (slice (k.val ∘ Joint.chart p) 0) x=0:=by rw [hs,j.flat]
  have he':iteratedDeriv 2 (slice (k.val ∘ Joint.chart p) 0) x=0:=by rw [hs,j.second]
  have hα:=alpha j.toRed j.side
  have hi:ChamberClock.admissible p:=⟨j.side.pos,⟨j.side.left,j.side.right⟩,hα.ne⟩
  have hoff:(k.mark (bp p)).2≠p.A:=by rw [k.point];exact (j.toRed.above j.side.hp).ne'
  have hX:Cross p (k.mark (bp p)) x:=k.point.symm ▸ j.edge
  obtain ⟨g⟩:=Joint.raw k.smooth hX.pos hX.zero hX.ray (sub_eq_zero.mpr hX.fix)
  obtain ⟨a⟩:=g.bundle hi j.grow.ne' hoff
  obtain ⟨G,P,r,hg,_,hr,hv⟩:=middle j.edge j.kink
  have hc:=ChamberSourceVariation.physical_cap (p:=p)
    ⟨j.side.pos,⟨j.side.left,j.side.right⟩,hα⟩ (.inr ⟨j.side.theta,j.beta.le⟩) hg hr hv
  have hk:=Wall.negative_rate j.side j.toRed
  have hb:ChamberMixed.Box p:=(Wall.force j.side (j.toRed.box j.side j.beta.le).choose_spec u j.toRed).1
  obtain ⟨M,hm,h0,h1⟩:=a.moments (j.reg k) he he' hi hc hb hk
  let B:= -κ p*M
  have hh:Joint.pivot p M=tiltD p B-b₀ p • bias:=by simp [Joint.pivot,tiltD,B,sub_eq_add_neg]
  have hd:col k.val (tiltD p B) (loc p x)=b₀ p*col k.val bias (loc p x):=by
    change col k.val (Joint.pivot p M) (loc p x)=0 at h0
    simp only [hh,col,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h0
    exact h0
  refine ⟨B,?_,?_,?_⟩
  · unfold B
    linarith only [mul_lt_mul_of_pos_left ((div_lt_iff₀ j.side.pos).mp hm) (neg_pos.mpr hk)]
  · rw [earns,hd,mul_div_cancel_right₀ _ (j.light k).ne',sub_self]
  change 0<Motion.Q k.val (loc p x) rad (Joint.pivot p M) at h1
  rw [Free,Joint.diffAt,hd]
  simp only [hh,Motion.Q,map_sub,map_smul,smul_eq_mul] at h1 ⊢
  linarith only [mul_pos h1 (j.light k)]
end Tip

end Spur
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
