import AscendRailMono261

/-! A hypothetical inaccessible four-cycle chamber forces
an opposite mixed saddle connection at the maximum and
a cubic return or an order-two or higher weak mark. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open FourCycles.One.Stable (Cross)
open Bautin (model)
open Bautin.Sky (Flight)
variable {p : Params} {m : Plane} {x : U} {E : ℝ}

theorem WideLast.no_front (h : WideLast p E) (hp : LargerSide p) (hd : h.Dual) :
    ¬Nonempty (Flight h.chart) := by
  rcases h.tr_nonneg.eq_or_lt with ht|ht
  swap; exact h.no_upper_strong hp hd ht
  rintro ⟨u⟩
  obtain ⟨hl,hu⟩ := Bautin.Sky.dual_first h hp hd u
  exact u.not_weak hu h.range hl (h.focused_of_trace ht.symm).zero

def WideLast.down_contact (h : WideLast p E) : Prop := ∃ r, Cross h.chart h.src r ∧
    deriv (FourCycles.Confinement.delta h.chart.field h.src) r=0 ∧
    iteratedDeriv 2 (FourCycles.Confinement.delta h.chart.field h.src) r=0 ∧
    iteratedDeriv 3 (FourCycles.Confinement.delta h.chart.field h.src) r<0

def WideLast.corner (h : WideLast p E) : Prop :=
  Nonempty (Flight h.chart.flipped) ∧ Nonempty h.Radii ∧
    ((0<h.chart.field.trace h.src ∧ h.down_contact) ∨
    (h.chart.field.trace h.src=0 ∧ Hopf.first (model h.chart) h.src=0))

theorem WideLast.corner_of_blocked (h : WideLast p E) (hp : LargerSide p)
    (hd : h.Dual) (hc : h.blocked) : h.corner := by
  have hh := h.no_front hp hd
  refine ⟨hc.resolve_left hh,h.roof_limits hh,?_⟩
  rcases (h.roof_case hp hd).resolve_left hh with ⟨ht,r,hc,h₁,h₂⟩|hs
  swap;exact .inr hs
  refine .inl ⟨ht,r,hc,h₁,h₂,?_⟩
  exact larger_cubic (p:=h.chart) (L:=0) (R:=r+1) h.range ht
    (FourCycles.enclosed_good hc.surrounds hc.zero) hc.pos hc.ray
    ⟨⟨⟨⟨hc.ray.pos,by linarith⟩,sub_eq_zero.mpr hc.fix⟩,h₁⟩,h₂⟩

theorem four_corner (hz : (x.val,m)∈Bautin.Lane) (ha : angularTag x.val=3)
    (hn : (field x).cycles.encard=4) (hf : ConnectedComponents.mk x∉Bautin.attached) :
    ∃ p : Params, LargerSide p ∧ p.field.cycles.encard=4 ∧
      JoinedIn U x.val (reflect (model p)) ∧
      ∀ E, E≤3*p.C → E≤p.e → ∃ h : WideLast p E, h.Dual ∧ h.corner := by
  obtain ⟨p,hp,hn,hj,h⟩ := four_reduced hz ha hn hf
  refine ⟨p,hp,hn,hj,?_⟩
  intro E he he'
  obtain ⟨t,hb,ht⟩ := h E he he'
  exact ⟨t,ht,t.corner_of_blocked hp ht hb⟩

end Chambers.Ascend
