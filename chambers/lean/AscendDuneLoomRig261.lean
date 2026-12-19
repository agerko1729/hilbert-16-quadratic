import AscendDuneLoomApproach261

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

variable {a:Scene p m} {k:Fold a x} {d:Base}
local notation "bp"=>Ascend.base
theorem Fold.root (k:Fold a x) (h:Bend p m x):
    ∀ᶠv:Pair in 𝓝 (codeP p,x),∀m,Bend (param v.1) m v.2→k.value v.1=0:=by
  have hv:=a.reg (sky h.side) h.edge.ray h.edge.zero
  have he:0<(a.mark (codeP p)).2:=a.point.symm ▸ h.edge.pos
  filter_upwards [k.unique,hv.1.eventually_analyticAt,continuousAt_fst.eventually a.solved,
    continuousAt_fst.eventually (a.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds he))] with v hK hA hz hu b hB
  have ht:=hB.good
  have he:=ht.toSun.upper_eq ht.pure hu hz hB.edge.pos hB.edge.zero
  subst b
  have hh:=hK ((a.slope_eq hA.differentiableAt).symm.trans hB.flat)
  change Δ (param v.1) (a.mark v.1) (k.turn v.1)=0
  rw [hh]
  exact sub_eq_zero.mpr hB.edge.fix
theorem Fold.tangent (k:Fold a x) (h:Bend p m x) {g:ℝ→Base} {j:ℝ→ℝ} (hg:HasDerivAt g d t)
    (he:g t=bp p) (hj:ContinuousAt j t) (hx:j t=x) (hs:∀ᶠy in 𝓝 t,∃m,Bend (fit p (g y)) m (j y)):
    col a.thread.val (0,d) (loc p x)=0:=by
  have hf:Tendsto (fun y=>(map p (g y),j y)) (𝓝 t) (𝓝 (codeP p,x)):=by
    have ht:ContinuousAt (fun y=>map p (g y)) t:=(map_reg p _).continuousAt.comp hg.continuousAt
    simpa [he,hx] using (ht.prodMk hj).tendsto
  have hv:(fun y=>k.value (map p (g y)))=ᶠ[𝓝 t] (fun _=>0):=by
    filter_upwards [hs,hf.eventually (k.root h)] with y hy hK
    obtain ⟨m,hm⟩:=hy
    exact hK m (by simpa [map] using hm)
  exact (k.velocity h hg he).unique ((hasDerivAt_const ..).congr_of_eventuallyEq hv)
theorem bend_scene (h:Bend p m x):Nonempty (Scene p m):=
  scene (sky h.side) h.edge.pos h.edge.zero (good_det (enclosed_good h.edge.surrounds h.edge.zero))

def pressure (p:Params) (D:Point→ℝ) (x:ℝ) (i b:ℝ):Point:=
  let v:Point:=i • Joint.pure p+b • shear
  v-(col D v (loc p x)/col D bias (loc p x)) • bias
theorem equal_velocity (h:Bend p m x) (j:Thread p m) (he:col j.val (0,d) (loc p x)=0)
    (hA:d.1=s*p.direction.A) (hE:d.2.1=s*p.direction.e+t):
    d=(pressure p j.val x s t).2:=by
  let v:=s • Joint.pure p+t • shear
  have hw:0<col j.val bias (loc p x):=j.push (sky h.side) h.edge h.flat (Load.light _ 0 1 (by simp))
  let z:=s*p.direction.j-d.2.2
  have hh:(0,d)=v-z • bias:=by
    ext <;> simp [v,z,bias,shear,Joint.pure,hA,hE]
  have ht:z=col j.val v (loc p x)/col j.val bias (loc p x):=by
    apply (eq_div_iff hw.ne').mpr
    rw [hh] at he
    simp only [col,map_sub,map_smul,smul_eq_mul] at he ⊢
    exact (sub_eq_zero.mp he).symm
  rw [ht] at hh
  exact congrArg Prod.snd hh
theorem pressure_zero (p:Params) (D:Point→ℝ) (x s:ℝ):
    pressure p D x s 0=s • Pitch.direction p D (loc p x):=by
  simp [pressure,Pitch.direction,col,smul_sub,smul_smul,mul_div_assoc]

theorem active_push (h:Bend p m x) (u:Flight p) {d:Base} (j:Thread p m)
    (he:col j.val (0,d) (loc p x)=0) (hA:d.1=s*p.direction.A) (hE:d.2.1=s*p.direction.e) (ht:s<0):
    ∃l:Lift u,∃r>0,∀y,0<y→ r*(1+y)≤(-1)*l.act d y:=by
  have hh:=equal_velocity (t:=0) h j he hA (by simpa)
  rw [pressure_zero] at hh
  change d=s • (Pitch.direction p j.val (loc p x)).2 at hh
  obtain ⟨l,r,hr,hR⟩:=Pitch.direction_active u h.side h.toRed j h.flat
  refine ⟨Wall.expand l s,-s*r,mul_pos (neg_pos.mpr ht) hr,fun y hy=>?_⟩
  rw [hh,Wall.expand_act]
  linarith only [mul_le_mul_of_nonneg_left (hR _ hy) (neg_nonneg.mpr ht.le)]
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
