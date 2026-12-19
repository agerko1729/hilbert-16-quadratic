import AscendDunePontoon261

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

namespace Stream
structure Course (c:Params) : Prop extends Sun c where
  turn : 0≤c.θ
  trace : c.α≤0
  margin : c.θ*(1+c.A)<c.α+c.β
theorem Course.back (h:Course c) : Bautin.Sky.Mismatch c.flipped := by
  apply Basin.Vale.mismatch h.toSun.flip.pos h.left h.right
  intro y hy
  obtain ⟨ha,hb⟩:=c.flipped_residues h.pos
  unfold Positive.correction
  rw [ha,hb]
  change -c.θ*(y-1/c.A)*(1+y)+(-c.α/c.A)*(y-1/c.A)+(-c.β/c.A)*(1+y)<0
  have ht:=h.turn
  have hv:=h.pos
  apply neg_of_mul_neg_right (a:=c.A^2) _ (sq_nonneg _)
  have he:c.A^2*(-c.θ*(y-1/c.A)*(1+y)+(-c.α/c.A)*(y-1/c.A)+(-c.β/c.A)*(1+y))=
    -c.A^2*c.θ*y*(1+y)-c.A*(c.α+c.β-c.θ)*(1+y)+c.α*(1+c.A):=by field_simp;ring
  rw [he]
  have hh:0<c.α+c.β-c.θ:=by linarith only [h.margin,mul_nonneg ht hv.le]
  linarith only [show 0≤c.A^2*c.θ*y*(1+y) by positivity,show 0<c.A*(c.α+c.β-c.θ)*(1+y) by positivity,
    mul_nonpos_of_nonpos_of_nonneg h.trace (add_pos zero_lt_one hv).le]

theorem Course.away (h:Course c) : 0<c.β := by
  linarith only [mul_nonneg h.turn (add_pos zero_lt_one h.pos).le,h.margin,h.trace]
theorem Course.altitude (h:Course (param v)) : 0≤v.2.2.2:=by
  rw [←Shelf.height_form,←height_eq h.toSun.range]
  have ha:=h.trace
  unfold Params.α at ha
  rw [div_le_iff₀ (add_pos zero_lt_one h.pos)] at ha
  linarith only [ha]
theorem course (h:Backing n false c m z) (hn:n≠0) (ht:0<c.θ) : Course c :=
  ⟨h.toSun,ht.le,(h.toGlass.alpha.1 h.signed).le,
    ChamberInputs.SmallSource.margin (h.toSun.small ht) h.good.away (h.toGlass.mark hn) h.up h.signed⟩
theorem keeps (h : Arrives 1 false false f v) (hp : Sun (param v))
    (hs : Sustains 1 false false v) :
    ∀ᶠ w in 𝓝 v,0≤w.2.2.2 → side false (param w).θ → Arrives 1 false false f w := by
  filter_upwards [eventually_eventually_nhds.mpr (h.united hp hs)] with w hw hv ht
  have ha:∃ᶠ u in 𝓝 w,u∈cell false false:=by
    rcases hv.eq_or_lt with hv|hv
    · exact arrives_cell hv.symm ht
    intro hn;exact hn.self_of_nhds ⟨hv,ht⟩
  exact (ha.and_eventually hw).mono fun _ ha=>⟨ha.1,ha.2 ha.1⟩
variable {r t:ℝ} {g:ℝ→Shelf.Site}
theorem progress (hst : r<t) (h : Arrives 1 false false f (g r))
    (hg : ∀s∈Icc r t,ContinuousAt g s)
    (hp : ∀s∈Ico r t, 0≤(g s).2.2.2 ∧ side false (param (g s)).θ ∧ Sun (param (g s)))
    (hu : ∀s∈Ico r t,Touch 1 false f (g s) → Sustains 1 false false (g s)) :
    Arrives 1 false false f (g t) := by
  apply arrived_left hst (hg t ⟨hst.le,le_rfl⟩)
  intro s hs
  have hi {u} (hv:u∈Icc r s):u∈Ico r t:=⟨hv.1,hv.2.trans_lt hs.2⟩
  apply Duets.forever (Q:=fun u=>Arrives 1 false false f (g u)) h _ _ s ⟨hs.1,le_rfl⟩
  · intro u hv hh
    have hv := hi hv
    have hx := keeps hh (hp u hv).2.2 (hu _ hv hh.touch)
    filter_upwards [(hg u (Ico_subset_Icc_self hv)).eventually hx] with x hx hv
    exact hx (hp x (hi hv)).1 (hp x (hi hv)).2.1
  intro u hv
  exact arrived_left hv.1 (hg _ (Ico_subset_Icc_self (hi (Ioc_subset_Icc_self hv))))


structure Sound (c:Params) : Prop extends Course c where
  good:Good c
  safe:¬circuit (model c)
theorem Sound.top (h:Sound c) : Top c:=Equal.top h.toSun h.away h.good.pure h.back
theorem sound_path (hst:r<t) (h:Touch 1 false f (g r))
    (hg:∀s∈Icc r t,ContinuousAt g s)
    (hp:∀s∈Ico r t,Sound (param (g s)) ∧ 0<(param (g s)).θ) :
    Arrives 1 false false f (g t):=by
  obtain ⟨hr,ht⟩:=hp _ ⟨le_rfl,hst⟩
  apply progress hst (h.arrives hr.toSun ht) hg
  · intro s hs;obtain ⟨h,ht⟩:=hp s hs
    exact ⟨h.toCourse.altitude,ht,h.toSun⟩
  intro s hs hh
  have h:=(hp s hs).1
  exact (hh.pontoon h.good h.safe h.top).sustains
end Stream

end Chambers.Ascend.Dune
