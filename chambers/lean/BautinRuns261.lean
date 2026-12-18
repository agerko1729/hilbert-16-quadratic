import BautinRect261
import BautinMeasure261

/-! Three connected strips cover the entire negative-T
chart away from recurrent saddle connections. We only use
uniqueness and the uniform window, not smooth splitting. -/
open Set Function Filter
open scoped Topology
noncomputable section
namespace Chambers.Bautin
variable {q c w : ℝ}

theorem Wide.pull (h : Wide q c) (he : circuit (F (pick q c))) : circuit (model (opposite q c)) :=
  h.toRange.push.orbital.carry_circuit (circuit_scale h.nz (h.horizontal_push.inverse.orbital.carry_circuit he))

def run := Ioo (1/3:ℝ) 1
def wall (w q : ℝ) := q∈run ∧ circuit (F (point (q,w)))

theorem window (hw : 0<w) (he : wall w q) :
    w<1/4 ∧ 7/10<q ∧ q<19/20 ∧ ∀ s, wall w s → s=q := by
  obtain ⟨h,hg⟩ := colored he.1.1 he.1.2 hw
  obtain ⟨ha,hb,hc,hd⟩ := h.unique h.pure (h.pull he.2)
  refine ⟨hg ▸ ha,hb,hc,fun s hs => ?_⟩
  obtain ⟨k,hk⟩ := colored hs.1.1 hs.1.2 hw
  exact hd _ _ k (hk.trans hg.symm) k.pure (k.pull hs.2)

inductive Rail where
  | high | low | far
  deriving DecidableEq

instance : Fintype Rail := ⟨{.high,.low,.far},by intro i; cases i <;> simp⟩

namespace Rail
variable (i : Rail)

def slab : Rail → Set ℝ
  | high => Ioi (1/4)
  | low | far => Ioo 0 (1/4)

def start : Rail → ℝ
  | high | low => 1/2
  | far => 39/40

def segment (q : ℝ) := Icc (min q i.start) (max q i.start)
def strip := {a : Plane | a.1∈run ∧ a.2∈i.slab ∧ ∀ q∈i.segment a.1, ¬wall a.2 q}
def patch := point '' i.strip

theorem valid : i.start∈run := by cases i <;> norm_num [start,run]
theorem test (hw : w∈i.slab) : 0<w ∧ w≠1/4 := by
  cases i
  · exact ⟨lt_trans (by norm_num : (0:ℝ)<1/4) hw,(show 1/4<w from hw).ne'⟩
  all_goals exact ⟨hw.1,hw.2.ne⟩

theorem clear (hw : w∈i.slab) : ¬wall w i.start := by
  intro h
  obtain ⟨_,hl,hr,_⟩ := window (i.test hw).1 h
  cases i <;> first | solve | norm_num [start] at hl | norm_num [start] at hr

theorem along (hw : w∈i.slab) : (i.start,w)∈i.strip := by
  refine ⟨i.valid,hw,fun q hq => ?_⟩
  have he : q=i.start := by simpa [segment] using hq
  rw [he];exact i.clear hw

theorem valid_seg (hq : q∈run) : i.segment q ⊆ run := by
  intro x hx
  exact ⟨(lt_min hq.1 i.valid.1).trans_le hx.1,hx.2.trans_lt (max_lt hq.2 i.valid.2)⟩

theorem bar (hq : (q,w)∈i.strip) : i.segment q ×ˢ {w} ⊆ i.strip := by
  rintro ⟨x,y⟩ ⟨hx,rfl⟩
  refine ⟨i.valid_seg hq.1 hx,hq.2.1,fun t ht => hq.2.2 t ?_⟩
  exact ⟨le_trans (le_min hx.1 (min_le_right _ _)) ht.1,ht.2.trans (max_le hx.2 (le_max_right _ _))⟩

theorem slab_join : IsPathConnected i.slab := by
  cases i
  · exact (convex_Ioi (1/4:ℝ)).isPathConnected ⟨1,by norm_num⟩
  all_goals exact (convex_Ioo (0:ℝ) (1/4)).isPathConnected ⟨1/8,by norm_num⟩

theorem joined : IsPathConnected i.strip := by
  have he : IsPathConnected ({i.start} ×ˢ i.slab) :=
    (isPathConnected_singleton _).prod i.slab_join
  have hr : {i.start} ×ˢ i.slab ⊆ i.strip := by rintro ⟨x,y⟩ ⟨rfl,hh⟩;exact i.along hh
  obtain ⟨a,ha,h⟩ := he
  refine ⟨a,hr ha,?_⟩
  rintro ⟨q,w⟩ hw
  refine ((@h (i.start,w) ⟨rfl,hw.2.1⟩).mono hr).trans ?_
  have hx : i.start∈i.segment q := ⟨min_le_right _ _,le_max_right _ _⟩
  have hy : q∈i.segment q := ⟨min_le_left _ _,le_max_left _ _⟩
  have hb : IsPathConnected (i.segment q ×ˢ {w}) :=
    ((convex_Icc _ _).isPathConnected ⟨q,hy⟩).prod (isPathConnected_singleton _)
  exact (hb.joinedIn (i.start,w) ⟨hx,rfl⟩ (q,w) ⟨hy,rfl⟩).mono (i.bar hw)

theorem connected : IsPathConnected i.patch := i.joined.image' fun _ h =>
  (point_cont h.1.1 h.1.2 (i.test h.2.1).1).continuousWithinAt

theorem regular {a : Plane} (ha : a∈i.patch) :
    (∃ q c, Wide q c ∧ pick q c=a) ∧ a∈BautinBands.canonical ∧ ¬circuit (F a) := by
  obtain ⟨⟨q,w⟩,hq,rfl⟩ := ha
  obtain ⟨hw,hne⟩ := i.test hq.2.1
  obtain ⟨h,hg⟩ := colored hq.1.1 hq.1.2 hw
  exact ⟨⟨_,_,h,rfl⟩,h.canonical.mpr (hg.trans_ne hne),
    fun he => hq.2.2 q ⟨min_le_left _ _,le_max_left _ _⟩ ⟨hq.1,he⟩⟩

theorem cover (hq : q∈run) (hw : 0<w) (hne : w≠1/4) (hc : ¬wall w q) :
    ∃ j : Rail, (q,w)∈j.strip := by
  rcases lt_or_gt_of_ne hne with h|h
  swap
  · exact ⟨.high,hq,h,fun _ _ he => h.not_gt (window hw he).1⟩
  by_cases he : ∀ x∈low.segment q, ¬wall w x
  · exact ⟨.low,hq,⟨hw,h⟩,he⟩
  push Not at he
  obtain ⟨x,hx,hx'⟩ := he
  obtain ⟨_,hm,hn,hu⟩ := window hw hx'
  refine ⟨.far,hq,⟨hw,h⟩,fun t ht ht' => ?_⟩
  have hq₁ := (le_max_iff.mp (show x≤max q (1/2) from hx.2)).resolve_right (by linarith)
  have he := hu t ht'
  have hq₂ := (min_le_iff.mp (show min q (39/40)≤x from ht.1.trans_eq he)).resolve_right (by linarith)
  exact hc (le_antisymm hq₁ hq₂ ▸ hx')

theorem all_patches {a : Plane} (ha : a∈BautinBands.canonical)
    (ht : BautinBands.T a.1 a.2<0) (hc : ¬circuit (F a)) : ∃ i : Rail, a∈i.patch := by
  have hb : a.2<0 := ((mul_pos_iff.mp ha.1).resolve_left fun h => ht.not_gt h.2).1
  obtain ⟨q,c,h,he⟩ := extract hb ht
  let w := gap q c
  have hv : point (q,w)=a := by unfold point w;rw [h.colored,he]
  obtain ⟨i,hi⟩ := cover (show q∈run from ⟨h.large,h.upper⟩) h.pos
    (h.canonical.mp (he.symm ▸ ha)) (fun h' => hc (hv ▸ h'.2))
  exact ⟨i,(q,w),hi,hv⟩
end Rail
end Chambers.Bautin
