import AscendDunePitchSignal261
import AscendPressBend261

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

namespace Pitch
open Dune.Course (integral)
variable {L R σ:ℝ} {V:ℝ→ℝ}

open Joint (Maps)
open FourCycles.Variation (restored dilated dilated_rate_general)
variable {J:Maps} {D:Point→ℝ} {β:Point} {U:ℝ→ℝ} {u:Flight p}

def direction (p:Params) (D:Point→ℝ) (β:Point):=
  Joint.pure p -(col D (Joint.pure p) β/col D bias β) • bias

theorem equal (he:col D (forceDir p σ) β=0) (hh:0<col D bias β):
    forceDir p σ=direction p D β:=by
  simp only [forceDir,col,map_sub,map_smul,smul_eq_mul] at he
  have hs:b₀ p+κ p*σ=col D (Joint.pure p) β/col D bias β:=(eq_div_iff hh.ne').mpr (sub_eq_zero.mp he).symm
  rw [direction,forceDir,hs]

theorem active (u:Flight p) (h:Joint.Regular J p D β) (w:LargerSide p) (hb:β.2=base p)
    (hz:D β=0) (he:col D rad β=0) (hk:κ p<0):
    ∃l:Lift u,∃r>0,∀y,0<y→ r*(1+y)≤l.act (direction p D β).2 y:=by
  have hB:0<col D bias β:=Load.positive h (sky w) hb (Load.light _ 0 1 (by simp)) hz he
  obtain ⟨σ,hσ,hs⟩:=choice h w hb hz he hk
  have hp:Port p (rate u) σ:=⟨w,fun _=>rate_cont u,fun _=>rate_pos u,hσ⟩
  obtain ⟨L,R,hl,hu,hr,hh⟩:=estimate u h w hb hz he hk hσ hs
  obtain ⟨c⟩:=hp.create hl hu hr hh
  obtain ⟨a,ha,hb⟩:=c.lower
  obtain ⟨b,r,hr,hT⟩:=Bautin.Sky.Press.allowance u (mul_pos (neg_pos.mpr hk) ha)
  refine ⟨(lever u c w).edit b,r,hr,fun y hy=>?_⟩
  rw [Lift.adjust _ _ hy,←equal hs hB]
  have hh:=action u c w hy (s:=0) (t:=0)
  simp only [pushed,zero_smul,add_zero,zero_mul] at hh
  rw [hh]
  have hK:=mul_le_mul_of_nonneg_right (hT _ (u.sheet_mem hy)) (add_pos zero_lt_one hy).le
  rw [show (u.sheet y).1=y/(1+y) from rfl] at hK
  field_simp at hK
  linarith only [hK,mul_le_mul_of_nonneg_left (hb y hy) (neg_pos.mpr hk).le]

theorem direction_active (u:Flight p) (w:LargerSide p) (j:Red p m x) (h:Thread p m)
    (hd:deriv (Δ p m) x=0):
    ∃l:Lift u,∃r>0,∀y,0<y→ r*(1+y)≤l.act (direction p h.val (loc p x)).2 y:=by
  have hX:Cross p (h.mark (base p)) x:=h.point.symm ▸ j.edge
  have h₀:gapD p h.mark (loc p x)=0:=sub_eq_zero.mpr hX.fix
  obtain ⟨g⟩:=Joint.raw h.smooth hX.pos hX.zero hX.ray h₀
  obtain ⟨q,hq⟩:=g.regular w.hp
  have hr:col h.val rad (x,base p)=0:=by
    rw [←radial (D:=h.val) (h.reg j.edge.ray j.edge.zero).1.differentiableAt]
    simpa only [Load.Thread.here] using hd
  have hk:κ p<0:=by
    have hz:0<p.R p.A:=(height_eq w.hp).trans_gt ((wide_alpha w).mp (alpha j w))
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hz) w.pos
  exact active u hq w rfl h₀ hr hk
end Pitch
end Arc
end Arch

end Chambers.Ascend.Dune
