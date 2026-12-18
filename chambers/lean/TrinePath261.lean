import TrineVacant261
import TrineLimit261

/-! Motion to the nodal rows. Only nondegenerate fields are
included on the paths. Rescaling the transverse coordinate
handles both signs of the constant. -/
open Set
noncomputable section
namespace Chambers.Trine.Data
open Chambers.Affine Wheel Chart FourRoots
variable {w : Data} {a t : ℝ}

theorem Good.scale (h : w.Good) (ha : a ≠ 0) : Pushes ((1,0),(0,a)) 0 w.f (w.F a) := by
  refine ⟨by simp [determinant,wedge,ha],?_⟩
  intro q
  unfold f F
  rw [(h.shape ha).rectangle,h.one.rectangle]
  ext <;> simp [pairH,ext_apply,act,hom,rect,row,Row.data,Duet.Hyper.Data.c,
    Duet.Hyper.Data.e,Duet.Hyper.Data.j,Duet.Hyper.Data.d,ha] <;> field_simp

theorem continuous_vary (w : Data) (ha : a ≠ 0) {x k : ℝ → ℝ} (hx : Continuous x) (hk : Continuous k) :
    Continuous (fun t => (w.vary (x t) (k t)).F a) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let W := fun t => (w.vary (x t) (k t)).row a
  have hm : Row.Motion W t := by
    constructor <;> unfold W row vary <;> fun_prop
  refine hm.shift (u:=fun t => (w.vary (x t) (k t)).m/a) ha ?_
  unfold m N vary;fun_prop

theorem Good.reached (h : w.Good) (ha : a ≠ 0) (hf : w.F a ∈ U) (hn : NoOrbit (w.F a)) :
    Row.Reached (w.F a) := by
  have he := (h.scale ha).regular.mp hf
  have ho := hn.push (h.scale ha).inverse
  obtain ⟨t,ht,b,hb,hv,hs⟩ := h.narrow
  have h₁ : JoinedIn U ((w.vary t w.k).F a) ((w.vary 1 w.k).F a) := by
    apply Twin.interval (w.continuous_vary ha continuous_id continuous_const) ht.2.le
    intro s hu
    change (w.vary s w.k).F a ∈ U
    rw [vary_start]
    rcases hu.2.eq_or_lt with rfl|hu'
    · rwa [shrink_one]
    have hq := h.favors ⟨ht.1.trans_le hu.1,hu'⟩
    exact (hq.late.scale ha).regular.mpr (hq.free he ho).1
  have hg (k : ℝ) (hk : k ∈ Icc w.k b) := h.vary ht.1 (h.k.trans_le hk.1) (hs k hk)
  have h₂ : JoinedIn U ((w.vary t w.k).F a) ((w.vary t b).F a) := by
    apply Twin.interval (w.continuous_vary ha continuous_const continuous_id) hb
    intro k hk
    have hv := hg k hk
    exact (hv.scale ha).regular.mpr (hv.barrier_free ((hs k hk).barrier hv.k)).1
  rw [vary_start w 1,shrink_one] at h₁
  have hj := h₁.symm.trans h₂
  let z := w.vary t b
  have hz := hg b ⟨hb,le_rfl⟩
  have hv' : (z.row a).feasible := (z.row a).criterion.mpr (sub_pos.mp hv).le
  exact ((hz.shape ha).reached hv' hj.target_mem (Duet.Hyper.vacancy hj hn) (hz.allUp ha)).along hj

end Chambers.Trine.Data