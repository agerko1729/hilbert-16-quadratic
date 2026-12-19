import AscendDuneRail261
import AscendDuneRiver261

open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend.Dune
open Chambers.Affine
open Offset (Raw)
open Duets (Source Low)
open Bautin.Sky (Pure)
variable {p : Raw} {m : Plane} {f : Coeff} {x : Last.Row} {n : ℕ}


variable {u : Site} {z : Plane}
theorem pure_river (h : Pure p.make) : River (Tests.chart p) := by
  intro a ha
  rw [←Tests.spec,field_eval] at ha
  rw [←Tests.spec,field_det]
  exact h a ha

theorem Canvas.single (h : Canvas u) (hp : Pure u.emit) (hx : 0<m.1) (hy : 0<z.1)
    (hm : vel u.emit m=0) (hz : vel u.emit z=0) : z=m := by
  have he (t : Plane) (ht : vel u.emit t=0) : (Tests.chart u.raw).field.eval (u.point t)=0 := by
    rw [←Tests.spec,field_eval,h.mark ht]
  have hl (t : Plane) (ht : 0<t.1) : 0<(u.point t).2 := by rw [Site.image];exact ht
  have hv := (pure_river (h.pure hp)).single (he z hz) (he m hm) (hl z hy) (hl m hx)
  rw [Site.image,Site.image] at hv
  have h₁ : z.1=m.1 := congrArg Prod.snd hv
  have h₂ : z.1+u.M*z.2+u.e=m.1+u.M*m.2+u.e := congrArg Prod.fst hv
  apply Prod.ext h₁
  exact mul_left_cancel₀ h.pos.ne' (by linarith only [h₁,h₂])

theorem dual_mark (hm : vel u.emit m=0) : vel u.dual.emit (Site.turn m)=0 := by
  rw [←Site.turn_eq,u.dualize.forward,Node.neg_vel,hm,neg_zero,act_zero]

theorem Canvas.other (h : Canvas u) (hp : Pure u.emit) (hx : 0<m.1) (hy : m.2<0)
    (hm : vel u.emit m=0) (hz : vel u.emit z=0) (hne : z≠m) (ha : u.a≠0) (hb : u.b≠0) :
    z.1<0 ∧ 0<z.2 := by
  have h₁ := congrArg Prod.fst hz
  have h₂ := congrArg Prod.snd hz
  rw [Site.eval] at h₁ h₂
  have h₃ : z.1≠0 := by intro he;exact ha (by simpa [he] using h₁)
  have h₄ : z.2≠0 := by intro he;exact hb (by simpa [he] using h₂)
  refine ⟨h₃.lt_or_gt.resolve_right (fun hh=>hne (h.single hp hx hh hm hz)),h₄.lt_or_gt.resolve_left ?_⟩
  intro ht
  have hw := h.dual.single (pure_dual hp) (m:=Site.turn m) (z:=Site.turn z)
    (neg_pos.mpr hy) (neg_pos.mpr ht) (dual_mark hm) (dual_mark hz)
  exact hne (by simpa [Site.turn] using congrArg Site.turn hw)

/-- Geometric data before choosing a signed saddle chart. -/
structure Span (u : Site) (m z : Plane) : Prop extends Canvas u where
  first : 0<m.1
  second : m.2<0
  west : z.1<0
  north : 0<z.2
  zero : vel u.emit m=0
  other : vel u.emit z=0
  pure : Pure u.emit

theorem Span.dual (h : Span u m z) : Span u.dual (Site.turn m) (Site.turn z) :=
  ⟨h.toCanvas.dual,neg_pos.mpr h.second,neg_neg_of_pos h.first,neg_neg_of_pos h.north,neg_pos.mpr h.west,
   dual_mark h.zero,dual_mark h.other,pure_dual h.pure⟩

theorem Span.direction (h : Span u m z) (ha : u.a≤0) : z.2-m.2<m.1-z.1 := by
  have hm := congrArg Prod.fst h.zero
  have hz := congrArg Prod.fst h.other
  simp only [Site.eval,Prod.fst_zero] at hm hz
  have he : u.a*(m.1-z.1)=m.1*z.1*((m.1-z.1)-u.M*(z.2-m.2)) := by
    linear_combination m.1*hz-z.1*hm
  have hv := mul_nonpos_of_nonpos_of_nonneg ha (sub_pos.mpr (h.west.trans h.first)).le
  rw [he] at hv
  have hh := nonneg_of_mul_nonpos_right hv (mul_neg_of_pos_of_neg h.first h.west)
  linarith only [hh,mul_lt_mul_of_pos_right h.hor (sub_pos.mpr (h.second.trans h.north))]

theorem Span.positive (h : Span u m z) : 0<u.a ∨ 0<u.b := by
  by_contra! hn
  have he := h.dual.direction hn.2
  dsimp [Site.turn] at he
  linarith only [he,h.direction hn.1]

theorem passive (h : x∈Last.sector n 2 0) (hu : Ready n u m)
    (hj : JoinedIn U x.val u.emit) (ha : u.a≠0) (hb : u.b≠0) :
    ∃z,Span u m z ∧ ((Chambers.profile x=(3,0,2,0) ∧ 0<tr u.emit z) ∨ (Chambers.profile x=(3,0,1,1) ∧ tr u.emit z<0)) := by
  have he := profile_eq (mk_eq_of_joined hj.joined_subtype)
  have hv {z : Plane} (hz : vel u.emit z=0) (hn : z≠m) : Span u m z := by
    obtain ⟨hl,ht⟩ := hu.toCanvas.other hu.pure hu.active.1 hu.active.2 hu.low.1.zero hz hn ha hb
    exact ⟨hu.toCanvas,hu.active.1,hu.active.2,hl,ht,hu.low.1.zero,hz,hu.pure⟩
  rcases Last.two h with h|h
  · have hg : (Zeros.sources u.emit).ncard=2 := congrArg (fun v=>v.2.2.1) (he.symm.trans h)
    have h₂ : ∃z∈Zeros.sources u.emit,z≠m := by
      by_contra! hh
      have hs := ncard_le_ncard (show Zeros.sources u.emit⊆{m} from hh)
      rw [hg,ncard_singleton] at hs;omega
    obtain ⟨z,hz,hn⟩ := h₂
    exact ⟨z,hv hz.1 hn,.inl ⟨h,hz.2.2⟩⟩
  have hg : (Zeros.sinks u.emit).ncard=1 := congrArg (fun v=>v.2.2.2) (he.symm.trans h)
  obtain ⟨z,hz⟩ := ncard_eq_one.mp hg
  have he : z∈Zeros.sinks u.emit := by simp [hz]
  exact ⟨z,hv he.1 (fun hh=>he.2.2.not_gt (hh.symm ▸ hu.low.1.warm)),.inr ⟨h,he.2.2⟩⟩
end Chambers.Ascend.Dune
