import AscendDuneSpurEnd261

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

variable {L R:ℝ}
def warm (p:Params) (r:ℝ):Params:={p with e:=p.e+r}
@[simp] theorem warm_zero (p:Params):warm p 0=p:=by simp [warm]
theorem up (p:Params) (t r:ℝ):warm (turn p t) r=turn p (t-r):=by
  simp only [warm,Channel.turn];congr 1;ring
theorem plus (h:Thread p m) (hs:Sun p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0):
    ∀ᶠr in 𝓝[>] (0:ℝ),0<h.val (x,base (warm p r)):=by
  have hu:HasDerivAt (fun r=>base (warm p r)) (0,1,0) 0:=
    (hasDerivAt_const ..).prodMk (((hasDerivAt_id' _).const_add p.e).prodMk (hasDerivAt_const ..))
  have he:=h.along hx (g:=fun r=>base (warm p r)) (by rw [warm_zero]) hu
  have hv:=h.push hs hx hd (Load.light _ 1 0 (by simp))
  let D:=fun r=>h.val (x,base (warm p r))
  have h₀:D 0=0:=by unfold D;rw [warm_zero,h.here];exact sub_eq_zero.mpr hx.fix
  have h₁:0<deriv D 0:=he.deriv.trans_gt hv
  filter_upwards [(eventually_nhdsWithin_sign_eq_of_deriv_pos h₁ h₀).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with t ht hh
  exact sign_eq_one_iff.mp (ht.trans (sign_pos (sub_pos.mpr hh)))

theorem block (hs:Good p) (hx:Cross p m x) (hd:deriv (Δ p m) x=0)
    (hL:L∈Ioo 0 x) (h₀:Δ p m L<0):∀ᶠr in 𝓝[>] (0:ℝ),¬Stays 1 false f (warm p r):=by
  obtain ⟨h⟩:=Load.thread hs.toSun hx.pos hx.zero (good_det (enclosed_good hx.surrounds hx.zero))
  obtain ⟨R,hR,hS⟩:=Duets.longer hx
  have hX:Duets.Span p m L x:=fun _ hr=>hS _ ⟨hL.1.trans_le hr.1,hr.2.trans hR.le⟩
  have hr:=hX L ⟨le_rfl,hL.2.le⟩
  have hu:ContinuousAt (fun u:Base=>h.val (L,u)) (base p):=
    (h.reg hr hx.zero).1.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  have hv:Tendsto (fun r=>base (warm p r)) (𝓝[>] (0:ℝ)) (𝓝 (base p)):=by
    have hg:Continuous (fun r=>base (warm p r)):=by unfold base warm;fun_prop
    simpa using (hg.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have he:0<(h.mark (base p)).2:=by rw [h.point];exact hx.pos
  filter_upwards [plus h hs.toSun hx hd,hv.eventually h.solved,
    hv.eventually (h.band hX hx.zero),hv.eventually (h.smooth.continuousAt.snd.eventually_mem (Ioi_mem_nhds he)),
    hv.eventually (hu.eventually_mem (Iio_mem_nhds ((h.here L).trans_lt h₀)))] with t h₁ he hv hy h₀ hw
  have hD:Ascend.Dip (warm p t) (h.mark (base (warm p t))) L x:=⟨he,hy,hL.2,hv,h₀,h₁⟩
  obtain ⟨a,z,hg⟩:=hw.1
  rw [hg.toSun.upper_eq hg.pure hg.up hg.zero hD.hy hD.he] at hD
  obtain ⟨x,_,hx,hx'⟩:=hD.repeller
  obtain ⟨y,hy,hv⟩:=hg.falls
  exact (hv x (hg.toGlass.ones hy hx).le hx).not_ge hx'
end Stitch
end Loom
end Arc
end Arch
end Chambers.Ascend.Dune
