import AscendDuneBraidCrest261
import AscendDuneLoomGraph261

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

namespace Braid
open FourCycles Confinement Restoration One.Stable
open Arch.Arc.Loom
open Basin (Area)
variable {p:Params} {s t:ℝ} {v:Shelf.Site}

open FourCycles.Restoration (Triple Neutral)
variable {L R:ℝ}
theorem admissible (w:Sun p) (h:Area p) (he:Cross p m x) (ht:p.field.trace m<0)
    (hd:deriv (Δ p m) x≤0):p.admissible:=
  (h.mode he ht hd).resolve_right (fun k=>w.left.not_gt k.2.2.1)
theorem ordinary (h:Sun p):p.nonexceptional:=(h.down.trans_le (div_nonneg h.left.le (sq_nonneg _))).ne
theorem Ceiling.cap (h:Ceiling p m) (hx:Cross p m x):IsLocalMax (Δ p m) x:=by
  obtain ⟨R,hR,hS⟩:=Duets.longer hx
  have hg:Δ p m x=0:=sub_eq_zero.mpr hx.fix
  filter_upwards [Ioo_mem_nhds hx.ray.pos hR] with y hy
  rw [hg];exact h y hy.1 (fun z hz=>hS z ⟨hz.1,hz.2.trans hy.2.le⟩)
theorem Ceiling.flat (h:Ceiling p m) (hx:Cross p m x):deriv (Δ p m) x=0:=(h.cap hx).deriv_eq_zero
theorem Ceiling.falls (h:Ceiling p m) (hx:Cross p m x) (w:Sun p) (k:Area p) (ht:p.field.trace m<0):
    iteratedDeriv 2 (Δ p m) x<0:=by
  have h₀:Δ p m x=0:=sub_eq_zero.mpr hx.fix
  have h₁:=h.flat hx
  have ha:AnalyticAt ℝ (Δ p m) x:=(hx.ray.regular hx.zero).1.sub analyticAt_id
  have hd:∀ᶠt in 𝓝[>] x,Δ p m t≤0:=by
    have hu:=h.cap hx;change ∀ᶠt in 𝓝 x, Δ p m t≤Δ p m x at hu
    rw [h₀] at hu;exact hu.filter_mono nhdsWithin_le_nhds
  by_contra! hi
  have hg:∀ᶠt in 𝓝[>] x,0<Δ p m t:=by
    rcases hi.eq_or_lt with hi|hi
    swap; exact rising₂ ha h₀ h₁ hi
    have h₂:Triple (Δ p m) 0 (x+1) x:=⟨⟨⟨⟨hx.ray.pos,lt_add_one _⟩,h₀⟩,h₁⟩,hi.symm⟩
    have h₃:=sink_cubic (admissible w k hx ht h₁.le) (ordinary w)
      ⟨enclosed_good hx.surrounds hx.zero,ht⟩ hx.pos hx.ray h₂
    rw [show 2=1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one] at hi
    rw [show 3=2+1 from rfl,iteratedDeriv_succ'] at h₃
    exact Arch.Arc.Loom.rising ha.continuousAt h₀ (rising₂ ha.deriv h₁ hi.symm h₃)
  obtain ⟨_,he,hg⟩:=(hd.and hg).exists
  exact hg.not_ge he
theorem Pin.ceiling (h:Pin f p m x):Ceiling p m:=fun _ hy hs=>h.floor hs hy
theorem Pin.bent (h:Pin f p m x):iteratedDeriv 2 (Δ p m) x<0:=h.ceiling.falls h.edge h.toSun h.small h.cold
theorem Pin.only (h:Pin f p m x) (hy:Cross p m y):y=x:=by
  obtain ⟨R,k⟩:=h.outer
  obtain ⟨L,hL,h₀⟩:=((show ∀ᶠs in 𝓝[>] (0:ℝ),s∈Ioo 0 (min x y) from
    Ioo_mem_nhdsGT (lt_min h.edge.ray.pos hy.ray.pos)).and
    ((sink_sign ⟨k.good,h.cold⟩).filter_mono nhdsWithin_le_nhds)).exists
  have hX:x∈Ioo L R:=⟨hL.2.trans_le (min_le_left ..),k.free _ h.edge⟩
  have hY:y∈Ioo L R:=⟨hL.2.trans_le (min_le_right ..),k.free _ hy⟩
  have hA:=admissible h.toSun h.small h.edge h.cold h.flat.le
  have ht:p.field.attractingFocus m:=⟨k.good,h.cold⟩
  have hb:=sink_bound (.inl hA) ht h.edge.pos (k.stem.part hL.1)
    (h₀ (k.stem L ⟨hL.1,(hX.1.trans hX.2).le⟩)) k.negD.ne
    (fun y hy=>sink_cubic hA (ordinary h.toSun) ht h.edge.pos
      (k.stem.part hL.1 y (Ioo_subset_Icc_self hy.1.1.1)) hy)
  have h₁:Neutral (Δ p m) L R x:=⟨⟨hX,sub_eq_zero.mpr h.edge.fix⟩,h.flat⟩
  have h₂:Neutral (Δ p m) L R y:=⟨⟨hY,sub_eq_zero.mpr hy.fix⟩,h.ceiling.flat hy⟩
  by_contra he
  apply hb;right;right;left
  rcases (show y≠x from he).lt_or_gt with hh|hh
  · exact ⟨_,_,hh,h₂,h₁⟩
  exact ⟨_,_,hh,h₁,h₂⟩

end Braid
end Chambers.Ascend.Dune
