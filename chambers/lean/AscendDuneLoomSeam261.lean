import AscendDuneLoomBlack261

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

namespace Wall
open Bautin.Sky (slope first_sign dual_rail first_weight res_expand)

variable {a:ℝ} {s:ℝ→Plane} {u:Flight p}
local notation "pole" => Bautin.Sky.dip
local notation "N" => Bautin.Sky.slope

open Joint (Maps)
variable {J:Maps} {D:Point→ℝ} {β:Point}

theorem reject (j:Red p m x) (w:LargerSide p) (he:deriv (Δ p m) x=0)
    (h:Level p a):False:=by
  obtain ⟨c⟩:=Load.thread (sky w) j.edge.pos j.edge.zero (good_det (enclosed_good j.edge.surrounds j.edge.zero))
  have hX:Cross p (c.mark (base p)) x:=c.point.symm ▸ j.edge
  have h₀:gapD p c.mark (loc p x)=0:=sub_eq_zero.mpr hX.fix
  obtain ⟨g⟩:=Joint.raw c.smooth hX.pos hX.zero hX.ray h₀
  obtain ⟨q,hq⟩:=g.regular w.hp
  have hr:col c.val rad (x,base p)=0:=by
    rw [←radial (D:=c.val) (c.reg j.edge.ray j.edge.zero).1.differentiableAt]
    simpa only [Load.Thread.here] using he
  exact black hq w rfl h₀ hr h

def gain (p:Params) (a:ℝ):=res p a 0*railB p a
theorem flip (w:LargerSide p):gain p.flipped a= -gain p a/p.A^3:=by
  simp only [gain,(dual_rail w _).1,(dual_rail w _).2]
  ring
theorem nonpos (u:Flight p):gain p (N u.b)≤0 ∧ (gain p (N u.b)=0→Level p (N u.b)):=by
  rcases lt_trichotomy u.firstValue (N u.b) with hl|he|hr
  · obtain ⟨ho,hp⟩:=east_sign u hl
    have hu:gain p (N u.b)<0:=mul_neg_of_neg_of_pos ho hp
    exact ⟨hu.le,fun h=>(hu.ne h).elim⟩
  · have hu:=level he
    exact ⟨by simp [gain,hu.start],fun _=>hu⟩
  obtain ⟨ho,hp⟩:=u.west_sign hr
  have hu:gain p (N u.b)<0:=mul_neg_of_pos_of_neg ho hp
  exact ⟨hu.le,fun h=>(hu.ne h).elim⟩
theorem cont (p:Params) (a:ℝ):Continuous (fun v=>gain (fit p v) a):=by
  simp only [gain,res,railB,off,Bautin.Sky.dip,Bautin.Sky.g,fit,Params.k];fun_prop
theorem no_back (u:Flight p) (w:LargerSide p) (j:Red p m x) (he:deriv (Δ p m) x=0):
    ∀ᶠv in 𝓝 (base p),¬Nonempty (Flight (fit p v).flipped):=by
  have hi:=nonpos u
  have hv:gain p (N u.b)<0:=hi.1.lt_of_ne fun hh=>reject j w he (hi.2 hh)
  filter_upwards [((cont p (N u.b)).continuousAt (x:=base p)).eventually_mem (Iio_mem_nhds hv),
    (continuousAt_fst (p:=base p)).eventually_mem (Ioi_mem_nhds w.pos)] with v hv hA ⟨r⟩
  have hs:gain (fit p v).flipped (N r.b)≤0:=(nonpos r).1
  rw [r.same_slope u rfl rfl,flip (larger_fit w hA)] at hs
  exact hs.not_gt (div_pos (neg_pos.mpr hv) (pow_pos hA _))
theorem no_front (u:Flight p.flipped) (w:LargerSide p) (j:Red p m x) (he:deriv (Δ p m) x=0):
    ∀ᶠv in 𝓝 (base p),¬Nonempty (Flight (fit p v)):=by
  have hi:=nonpos u
  have hv:gain p.flipped (N u.b)<0:=hi.1.lt_of_ne fun hh=>reject j w he ((hi.2 hh).to_front w)
  rw [flip w,div_lt_iff₀ (pow_pos w.pos _),zero_mul,neg_lt_zero] at hv
  filter_upwards [((cont p (N u.b)).continuousAt (x:=base p)).eventually_mem (Ioi_mem_nhds hv)] with v hv ⟨r⟩
  have hs:gain (fit p v) (N r.b)≤0:=(nonpos r).1
  rw [r.same_slope u rfl rfl] at hs
  exact hs.not_gt hv
end Wall
end Loom
end Arc
end Arch

end Chambers.Ascend.Dune
