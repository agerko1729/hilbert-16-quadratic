import AscendFlatAngle261
import AscendFlatProfile261

/-! A chamber permits generic selection of a fixed-gap
horizontal index. At that index any obstruction at a dual
maximum must be a nonshrinking cubic contact. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Ascend
open FourCycles (Params)
open Bautin (model opposite)
open Bautin.Sky (Flight)
open Chambers.Affine
variable {p : Params} {m : Plane} {x : U} {E : ℝ}

def obstacle (p : Params) := ∃ c, Bautin.Wide p.q c ∧
  Bautin.gap p.q c=angularGap p ∧ Nonempty (Flight (opposite p.q c).flipped)

theorem obstacle_unique {r : Params} (h : obstacle p) (k : obstacle r)
    (h₀ : angularGap p=angularGap r) : p.q=r.q := by
  obtain ⟨c,h,he,⟨u⟩⟩ := h
  obtain ⟨d,k,hf,⟨v⟩⟩ := k
  obtain ⟨b,hb,ht,hh⟩ := Bautin.Wide.gap_exists k.pos (k.small ⟨v⟩)
  have he' := he.trans (h₀.trans (hf.symm.trans hh))
  exact BautinWall.unique h.shape k.shape (h.arc u he' hb ht) (k.arc v hh hb ht)

theorem Stack.avoids (s : Stack p m) (hp : LargerSide p) (hb : 0≤p.β)
    (hu : model p∈U) : ∃ r, LargerSide r ∧ 0≤r.β ∧ Nonempty (Stack r m) ∧
      JoinedIn U (model p) (model r) ∧ ¬obstacle r := by
  by_cases he : obstacle p
  swap;exact ⟨p,hp,hb,⟨s⟩,JoinedIn.refl hu,he⟩
  obtain ⟨q,hq,h,hb',hk,hj⟩ := (eventually_mem_nhdsWithin.and
    ((s.swivels hp hb hu).filter_mono (show 𝓝[>] p.q≤𝓝 p.q from nhdsWithin_le_nhds))).exists
  refine ⟨swivel p m q,h,hb',hk,hj,?_⟩
  intro hf
  have hh := obstacle_unique hf he (gap_swivel h.left h.right)
  exact (show p.q<q from hq).ne' hh

theorem WideLast.cubic_of_clear_angle (h : WideLast p E) (hp : LargerSide p)
    (hd : h.Dual) (hc : h.blocked) (ho : ¬obstacle p) :
    Nonempty (Flight h.chart.flipped) ∧ Nonempty h.Radii ∧
      0<h.chart.field.trace h.src ∧ h.down_contact := by
  obtain ⟨hu,hs,hh|⟨ht,h₁⟩⟩ := h.corner_of_blocked hp hd hc
  · exact ⟨hu,hs,hh⟩
  rw [(wide_vertex h.range h.zero h.upper ht).1] at h₁
  obtain ⟨c,hr,he⟩ := (h.focused_of_trace ht).restore h₁ (h.weak_strength hp hd ht)
  exfalso
  apply ho
  refine ⟨c,hr,?_,?_⟩
  · have hh := gap_form hr
    rw [he] at hh
    exact hh.symm
  rw [←he] at hu
  exact hu

theorem four_cubic (hz : (x.val,m)∈Bautin.Lane) (ha : angularTag x.val=3)
    (hn : (field x).cycles.encard=4) (hf : ConnectedComponents.mk x∉Bautin.attached) :
    ∃ p : Params, LargerSide p ∧ p.field.cycles.encard=4 ∧
      JoinedIn U x.val (reflect (model p)) ∧ ¬obstacle p ∧
      ∀ E, E≤3*p.C → E≤p.e → ∃ h : WideLast p E, h.Dual ∧
        Nonempty (Flight h.chart.flipped) ∧ Nonempty h.Radii ∧
        0<h.chart.field.trace h.src ∧ h.down_contact := by
  obtain ⟨p,a,⟨s⟩,hp,hb,ht,hj⟩ := four_frame hz ha hn
  obtain ⟨r,h,hb,⟨s'⟩,hg,ho⟩ := s.avoids hp hb ((reflect_U _).mp hj.target_mem)
  have hr := hj.trans (reflected_path _ hg)
  have hc := (reflected_total hr).trans hn
  refine ⟨r,h,hc,hr,ho,?_⟩
  intro E he he'
  obtain ⟨l⟩ := wide_maximize h s' hb hg.target_mem he'
  have hb := (l.alternative h he hr).resolve_left hf
  have hd : l.Dual := fun n => (l.totals hr n).trans hc
  exact ⟨l,hd,l.cubic_of_clear_angle h hd hb ho⟩

end Chambers.Ascend