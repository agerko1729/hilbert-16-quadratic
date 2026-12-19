import AscendDuneChannelBay261
import AscendDuneChannelBack261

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
variable {c : Params} {z : Plane} {b : Bool}
local notation "param" => Shelf.form
local notation "codeP" => Shelf.code
variable {v : Shelf.Site}
open FourCycles Confinement
open FourCycles.One.Stable (Cross)
open Bautin.Sky (Flight Roof)
open Duets (regular_cross)
open FourCycles.Restoration FourCycles.One.Stable
local notation "Δ" => Duets.D
open Fence.Port (Pair)
variable {x y : ℝ}
open Duets (Limits Free Stem)
variable {R : ℝ}

namespace Channel
open Dune.Stream (lo hi)
open Bautin.Sky (Mismatch)
variable {t:ℝ}

def turn (c:Params) (t:ℝ):Params:={c with e:=c.e-t}
@[simp] theorem initial (c:Params):turn c 0=c:=by simp [turn]
theorem impact (c:Params) (t y:ℝ):(turn c t).R y=c.R y-t*y:=by
  unfold turn Params.R Params.xNull;dsimp;ring
theorem steady (c:Params):Continuous (fun t=>codeP (turn c t)):=by
  dsimp [Shelf.code,turn,Ascend.height,base,Ascend.ceiling,Params.t];fun_prop
theorem pressure (h:Sun c) (ht:0<t):Heat (turn c t) c ∧ Heat c.flipped (turn c t).flipped:=by
  refine ⟨⟨rfl,rfl,?_⟩,⟨rfl,rfl,?_⟩⟩
  · intro y hy;dsimp [turn];linarith only [mul_pos ht hy]
  intro y hy
  have ha:=h.pos
  dsimp [Params.flipped,turn];field_simp;linarith only [mul_pos (mul_pos ha ht) hy]
theorem base (h:Backing n false c m z) (ht:c.θ<0):Lane c:=
  ⟨h.toSun,ht,(h.toGlass.alpha.1 h.signed).le,h.good.away⟩
def duration (c:Params):=c.R c.A/c.A
theorem duration_pos (h:Backing n false c m z):0<duration c:=by
  unfold duration;rw [Stream.start h.toSun]
  exact div_pos (mul_pos (neg_pos.mpr (h.toGlass.alpha.1 h.signed)) (add_pos zero_lt_one h.pos)) h.pos
theorem arrives (h:Sun c): (turn c (duration c)).α=0:=by
  change -(turn c (duration c)).R c.A/(1+c.A)=0
  rw [impact,duration,div_mul_cancel₀ _ h.pos.ne',sub_self,neg_zero,zero_div]
theorem active (h:Sun c) (ht:t<duration c):0<(turn c t).R c.A:=by
  rw [impact,sub_pos];exact (lt_div_iff₀ h.pos).mp ht
theorem driven (h:Lane c) (ht:t∈Icc 0 (duration c)):Lane (turn c t):=by
  have he:0<1+c.A:=add_pos zero_lt_one h.pos
  refine ⟨⟨h.pos,h.left,h.right,h.down,h.gap⟩,h.turn,?_,?_⟩
  · apply div_nonpos_of_nonpos_of_nonneg _ he.le
    change -(turn c t).R c.A≤0
    rw [impact];linarith only [(le_div_iff₀ h.pos).mp ht.2]
  change 0<(turn c t).R (-1)/(1+c.A)
  rw [impact]
  exact div_pos (by linarith only [(div_pos_iff_of_pos_right he).mp h.away,ht.1]) he
theorem exit (h:Good c) (ht:0≤t): Stream.Exit (turn c t):=by
  intro y hy hh
  have he:0<c.R (-1):=(div_pos_iff_of_pos_right (add_pos zero_lt_one h.pos)).mp h.away
  have hr:0<c.R y:=hy.eq_or_lt.elim (fun e=>e ▸ he) (fun he'=>Dune.rise h.pure hh he' he.le)
  rw [impact]
  exact sub_pos.mpr ((mul_nonpos_of_nonneg_of_nonpos ht hh.le).trans_lt hr)
theorem advance (h:Backing 1 false c m z) (ht:c.θ<0) (hi:t∈Icc 0 (duration c))
    (hp:Stream.Entry (turn c t)):Good (turn c t) ∧ ¬circuit (model (turn c t)):=by
  have hg:=(driven (base h ht) hi).bay hp (exit h.good hi.1)
  refine ⟨hg,?_⟩
  rcases hi.1.eq_or_lt with rfl|hh
  · rw [initial];exact fun e=>(regular_iff _).mp h.live (.inr (.inr (.inr e)))
  obtain ⟨hu,hv⟩:=pressure h.toSun hh
  exact fun e=>(hg.toSun.emits hg.pure e).elim (h.toGlass.cool h.falls hu) (h.heat_back ht hv)
end Channel

end Chambers.Ascend.Dune
