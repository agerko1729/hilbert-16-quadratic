import ZephyrFolds261
import AscendDuneBraidSmall261
import AscendDuneRillConnect261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {q0 : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}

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

open Bautin.Sky (Tent res off g)
local notation "δ₀" => Bautin.Sky.dip
namespace Zephyr
variable {p d:Params} {s w:ℝ}

def AllHigh (p:Params) (m:Plane):=∀⦃x⦄,Cross p m x → 0<deriv (Δ p m) x
def Safe (p:Params):=1/3<p.q ∨ Focused.strength p<5 ∨ Ascend.score p<0
theorem safe_of_score (hp:Basin.Area p):0≤Ascend.score p:=by
  have hv:=hp.pos
  have hk:=hp.k_pos
  have he:p.f p.p*(p.k*(1+p.A)^2)=p.k-p.q*p.A:=by
    unfold Params.f Params.p;field_simp;unfold Params.k;ring
  have hu:=mul_le_mul_of_nonneg_right hp.cut (show 0≤p.k*(1+p.A)^2 by positivity)
  rw [mul_assoc,he] at hu
  unfold Ascend.score;linarith only [hu]
theorem safe_near (hp:Sun (param v)) (h:Safe (param v)):∀ᶠw in 𝓝 v,Safe (param w):=by
  rcases h with h|h|h
  · exact (continuousAt_fst.fst.eventually_mem (Ioi_mem_nhds h)).mono fun _ he=>.inl he
  · have hr:ContinuousAt (fun w:Shelf.Site=>Focused.strength (param w)) v:=by
      simp only [Focused.strength,Shelf.form];fun_prop
    exact (hr.eventually_mem (Iio_mem_nhds h)).mono fun _ he=>.inr (.inl he)
  have hr:ContinuousAt (fun w:Shelf.Site=>Ascend.score (param w)) v:=by
    have ha:0<v.2.1:=hp.pos
    have hq:0<v.1.1:=hp.left
    have hk:0<1-v.1.1:=hp.k_pos
    simp only [Ascend.score,Params.β,Params.R,Params.xNull_eq,Params.θ,Params.k,Params.p,Params.t,Shelf.form]
    fun_prop (disch:=positivity)
  exact (hr.eventually_mem (Iio_mem_nhds h)).mono fun _ he=>.inr (.inr he)

theorem Safe.high (h:Safe p) (hp:Good p) (ht:0<p.θ) (hs:p.field.trace m<0):AllHigh p m:=by
  intro x hx
  by_contra! hn
  have hh:=Braid.region hp.toSun ht hp.away.le hx hs hn
  rcases h with h|h|h
  · exact hh.high.not_ge h.le
  · exact h.not_ge hh.strength
  exact h.not_ge (safe_of_score hh)
variable {R:ℝ}
theorem amount (h : Dock c m R) (ht : c.field.trace m<0) (hh : AllHigh c m) :
    (c.field.nest m).encard=1 := by
  have hl {x y : ℝ} (hx : Cross c m x) (hy : Cross c m y) : ¬x<y := by
    intro he
    have hg (t) (hv : t∈Icc x y) := h.stem _ ⟨hx.ray.pos.trans_le hv.1,hv.2.trans (h.free y hy).le⟩
    obtain ⟨t,ht',hv,hs⟩ := find_cross false (f:=Δ c m) he
      (fun t he=>((hg t he).regular h.zero).1.sub analyticAt_id)
      ⟨(sub_eq_zero.mpr hx.fix).ge,(sub_eq_zero.mpr hy.fix).le⟩
    exact (hh ⟨h.zero,h.upper,hg _ ht',sub_eq_zero.mp hv⟩).not_ge hs
  apply le_antisymm
  · apply (nest_hits c m).trans (encard_le_one_iff_subsingleton.mpr ?_)
    intro x hx y hy
    let X : Cross c m x := ⟨h.zero,h.upper,hx.1,sub_eq_zero.mp hx.2⟩
    let Y : Cross c m y := ⟨h.zero,h.upper,hy.1,sub_eq_zero.mp hy.2⟩
    exact le_antisymm (le_of_not_gt (hl Y X)) (le_of_not_gt (hl X Y))
  obtain ⟨x,hx⟩ := h.cross ht
  exact one_le_encard_iff_nonempty.mpr ⟨_,strong_orbit hx.periodic hx.zero (horiz c) ht.ne hx.surrounds⟩

theorem rig (h : Dock c m R) (ht : c.field.trace m<0) (hh : AllHigh c m) : Rig 1 true c := by
  have hu := h.toGood.regular h.upper h.zero ht.ne h.safe (fun _ hx=>(hh hx).ne') h.top.lower
  have hv : sizes (model c) m=twins 1 := by
    unfold sizes
    rw [model_field,h.top.only h.toGood h.upper h.zero,amount h ht hh]
    rfl
  obtain ⟨z,hz,he⟩ := h.rear
  exact ⟨m,z,⟨⟨h.toSun,hu,h.pure,h.upper,h.zero,hz,he,hv⟩,ht,h.toGood.back he hz⟩⟩


end Zephyr
end Chambers.Ascend.Dune
