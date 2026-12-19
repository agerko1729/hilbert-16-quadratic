import SkiesHollyClimb261
open Set Filter Function
open scoped Topology
noncomputable section
namespace Chambers.Skies.Median.Haven.Holly
open Ascend Ascend.Basin
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open FourCycles.Confinement (HasRay)
open Bautin (model)
open Ascend.Shelf (grade)
variable {v:Deck} {p:Params} {f:Coeff} {x y:ℝ}
local notation "δ" => FourCycles.Confinement.delta
open ChamberWeakBound (X)
open Dune (Rest Sun)
open Larch (Bank Proper Sap Grove)

variable {m:Plane} {I J L R:ℝ}
open FourCycles FourCycles.One.Stable
open FourCycles.Confinement (disk_return horiz)
open Vale (Core Under)

variable {b:ℝ}

open Sycamore (Twin Plot Banked Pass)
variable {g:ℝ→Params} {t s:ℝ} {n:ℝ→Plane}

variable {a r u:ℝ}

variable {d:ℝ}

structure Hill (v:Deck) (p:Params) (m:Plane) (y d:ℝ):Prop extends Band v p m where
  one:Alone p m
  yd:y∈Ioo (0:ℝ) 1
  price:well p y<0
  dir:d∈Ioo (0:ℝ) y
  clean:grade (climb p d (peak p d))≠0
namespace Hill
variable (h:Hill v p m y d)
include h
theorem height:0<peak p d:=h.one.height h.dir.1
theorem top:(climb p d (peak p d)).R p.A=0:=by
  rw [climb_R,peak,div_mul_cancel₀ _ (add_pos h.span.pos h.dir.1).ne',add_neg_cancel]
theorem deep (ht:t<peak p d):(climb p d t).R p.A<0:=by
  have he:=(lt_div_iff₀ (add_pos h.span.pos h.dir.1)).mp ht
  rw [climb_R];linarith only [he]
theorem bill (ht:0≤t):well (climb p d t) y≤well p y:=by
  rw [climb_well h.yd.1]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ht (sq_nonneg y)) (sub_nonpos.mpr h.dir.2.le))
theorem shape (ht:t∈Icc 0 (peak p d)):Span (climb p d t):=by
  have hp:=h.span
  have hi:Index (climb p d t):=⟨hp.low,hp.high,hp.ne,hp.force,hp.theta⟩
  have hb:=add_pos zero_lt_one hp.pos
  have hm:(climb p d t).R p.A≤0:=by
    rcases ht.2.eq_or_lt with rfl|hh
    · exact h.top.le
    exact (h.deep hh).le
  refine ⟨hi,hp.q,hp.C,hp.large,div_nonneg (neg_nonneg.mpr hm) hb.le,?_,y,Ioo_subset_Icc_self h.yd,(h.bill ht.1).trans_lt h.price⟩
  have he:=hp.gap
  change -p.R p.A/(1+p.A)<p.A*(p.R (-1)/(1+p.A)) at he
  change -(climb p d t).R p.A/(1+p.A)<p.A*((climb p d t).R (-1)/(1+p.A))
  rw [←mul_div_assoc,div_lt_div_iff_of_pos_right hb] at he ⊢
  rw [climb_R,climb_R]
  linarith only [he,mul_nonneg ht.1 (mul_nonneg h.dir.1.le hb.le)]
theorem positive (ht:t∈Icc 0 (peak p d)):0<v.L (climb p d t):=by
  by_contra! hh
  have hc:Continuous (fun t=>code (climb p d t)):=by unfold code base climb;dsimp;fun_prop
  have hi:Continuous (fun t=>v.L (climb p d t)):=v.L_cont.comp hc
  have hr:0<v.L (climb p d 0):=by rw [climb_zero];exact h.high
  obtain ⟨s,hs,he⟩:=intermediate_value_Icc' ht.1 hi.continuousOn ⟨hh,hr.le⟩
  exact unbroken v (climb p d s) h.go (h.shape ⟨hs.1,hs.2.trans ht.2⟩) he
end Hill
end Chambers.Skies.Median.Haven.Holly