import BendHigh261
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank.Slopes
variable {g : ℝ} {w v : Slopes}
abbrev unitTime := Icc (0:ℝ) 1
def blend (t : unitTime) (x y : ℝ) := (1-(t:ℝ))*x+(t:ℝ)*y
theorem blend_pos (t : unitTime) {x y : ℝ} (hx : 0<x) (hy : 0<y) : 0<blend t x y := by
  rcases t.2.1.eq_or_lt with he|he
  · simpa [blend,←he] using hx
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.2.2) hx.le) (mul_pos he hy)

def slide (w v : Slopes) (t : unitTime) : Slopes := ⟨blend t w.j v.j,blend t w.u v.u,blend t w.e v.e⟩
theorem Sector.slide (h : w.Sector g) (k : v.Sector g) (t : unitTime) : (w.slide v t).Sector g := by
  refine ⟨h.unit,?_,?_,?_,?_,blend_pos t h.left k.left,?_⟩
  · have hh := blend_pos t (sub_pos.mpr h.j) (sub_pos.mpr k.j)
    dsimp [Slopes.slide,blend] at *;linarith only [hh]
  · have hh := blend_pos t h.sign k.sign
    dsimp [Slopes.slide,blend] at *;linarith only [hh]
  · have hh := blend_pos t (sub_pos.mpr h.u) (sub_pos.mpr k.u)
    dsimp [Slopes.slide,blend] at *;linarith only [hh]
  · have hh := blend_pos t h.k k.k
    dsimp [Slopes.slide,Slopes.k,blend] at *;linarith only [hh]
  have hh := blend_pos t (sub_pos.mpr h.right) (sub_pos.mpr k.right)
  dsimp [Slopes.slide,blend] at *;linarith only [hh]

theorem Sector.family (h : w.Sector g) (k : v.Sector g) (x : ℝ) :
    Well.Family (fun t => (w.slide v t).F g x) := by
  have hj : Continuous (fun t => 1+(w.slide v t).j) := by unfold Slopes.slide blend;fun_prop
  have hp : Continuous (fun t => (w.slide v t).p) := continuous_const.div hj
    (fun t => ne_of_gt (by linarith only [(h.slide k t).j]))
  refine ⟨hp,?_,?_,?_,continuous_const⟩ <;>
    dsimp [F,a,b,c,S,Slopes.k,Slopes.slide,blend] <;>fun_prop

def shelf (w v : Slopes) (g x : ℝ) : Set unitTime := {t | (w.slide v t).Clear g x}
theorem Sector.open_shelf (h : w.Sector g) (k : v.Sector g) (x : ℝ) : IsOpen (shelf w v g x) := by
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  change (w.slide v t).Clear g x at ht
  have hh := (h.slide k t).prime ht
  obtain ⟨hp,ha,hb,hc,hg⟩ := h.family k x
  have hr : Continuous (fun t => (w.slide v t).S x) := by
    dsimp [S,Slopes.k,Slopes.slide,blend];fun_prop
  let V := fun t => (w.slide v t).F g x
  have hwidth : Continuous (fun t => (V t).width) := by unfold Well.width V;fun_prop
  have hseed := (h.family k x).seed
  have hmerit : ContinuousAt (fun u => (V u).score) t := by
    have ha' := (sub_pos.mpr hh.right).ne'
    have hb' := (add_pos zero_lt_one hh.left).ne'
    have hc' := (add_pos zero_lt_one (hh.left.trans hh.lower)).ne'
    have hv : Continuous (fun t => (V t).T-2*(V t).A) := by unfold Well.T Well.A V;fun_prop
    have hu : Continuous (fun t => (V t).A) := by unfold Well.A V;fun_prop
    have hk : ContinuousAt (fun u => (V u).testScore) t :=
      ((((continuousAt_const.add hp.continuousAt).add
        (continuousAt_const.div (ha.continuousAt.sub continuousAt_const) ha')).sub
        (continuousAt_const.div (continuousAt_const.add hb.continuousAt) hb')).sub
        (continuousAt_const.div (continuousAt_const.add hc.continuousAt) hc'))
    exact (hv.continuousAt.mul hk).sub hu.continuousAt
  filter_upwards [hr.continuousAt.eventually_const_lt ht.sum,
    (hseed.pow 2).continuousAt.eventually_lt hwidth.continuousAt hh.gap,
    hmerit.eventually_const_lt hh.merit] with u hu hv hm
  have he := h.slide k u
  change 0<((w.slide v u).F g x).score at hm
  rw [he.merit ht.pos] at hm
  exact ⟨ht.pos,hu,(he.gap ht.pos).mpr hv,sub_pos.mp (pos_of_mul_pos_right hm he.amp.le)⟩

theorem Sector.uniform (h : w.Sector g) (k : v.Sector g) :
    ∃ x,∀t:unitTime,(w.slide v t).Clear g x := by
  have hc : (univ : Set unitTime)⊆⋃x,shelf w v g x := by
    intro t _
    obtain ⟨x,hx⟩ := (h.slide k t).exists_height
    exact mem_iUnion_of_mem x hx
  have hd : Directed (· ⊆ ·) (shelf w v g) := fun x y => ⟨max x y,
    fun t ht => (h.slide k t).raise ht (le_max_left _ _),
    fun t ht => (h.slide k t).raise ht (le_max_right _ _)⟩
  obtain ⟨x,hx⟩ := isCompact_univ.elim_directed_cover _ (h.open_shelf k) hc hd
  exact ⟨x,fun t => hx (mem_univ t)⟩

end Chambers.Flank.Slopes