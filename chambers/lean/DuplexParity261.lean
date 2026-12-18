import DuplexEven261

/-! Negative or zero shear. Move the transverse coefficient
to the damping exclusion face and keep the equilibrium pair
fixed by increasing the residual discriminant margin. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Parity
open Offset (Raw)
open Chambers.Fence.Fact Chambers.Affine
variable {p : Raw} {m n : Plane} {u : Shape} {b : ℝ}

def move (u : Shape) (x : ℝ) : Shape :=
  {u with s:=x, P:=u.P+max 0 (x^2-u.s^2)}
theorem start_move (u : Shape) : move u u.s=u := by simp [move]
theorem move_base (h : u.Base) (x : ℝ) : (move u x).Base := by
  refine ⟨h.lo,h.hi,h.right,?_⟩
  change x^2<4*(u.P+max 0 (x^2-u.s^2))
  linarith only [h.gap,le_max_left 0 (x^2-u.s^2),le_max_right 0 (x^2-u.s^2)]
theorem move_width (h : u.Base) (x : ℝ) : u.width≤(move u x).width := by
  unfold Shape.width
  apply mul_le_mul_of_nonneg_left
  · exact le_add_of_nonneg_right (le_max_left 0 _)
  have := sub_pos.mpr h.hi
  have := h.lo
  have := h.right
  positivity
theorem move_start (h : u.Base) {x : ℝ} (hx : u.s≤x) : u.start≤(move u x).start := by
  unfold Shape.start Shape.d
  change 1+2*u.q-u.q*(1-u.D-u.s)≤1+2*u.q-u.q*(1-u.D-x)
  linarith only [mul_le_mul_of_nonneg_left hx h.lo.le]
theorem move_cont (u : Shape) (b : ℝ) : Continuous (fun x => (move u x).F b) := by
  dsimp only [Shape.F,move,Shape.curve,Shape.d,Raw.make];fun_prop

theorem even_low (h : u.Base) (hb : b≤0) (hw : b^2<u.width) (ht : b<u.start) : ¬Odd (u.F b) M := by
  intro ho
  have hd : 0<u.d := (h.ends hw).toOval.damping hb zero_lt_one ((carries (h.ends hw)).mpr ho.live)
  have hy : u.s≤1-u.D := (sub_pos.mp (pos_of_mul_pos_right hd h.lo.le)).le
  let S := Icc u.s (1-u.D)
  have he (x : ℝ) : Ends ((move u x).curve b) M (move u x).N :=
    (move_base h x).ends (hw.trans_le (move_width h x))
  have ht' (x : ℝ) (hx : x∈S) : tr ((move u x).curve b).make M<0 := by
    rw [Shape.tm];exact sub_neg.mpr (ht.trans_le (move_start h hx.1))
  let : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Icc
  have hc : IsLocallyConstant (fun z : S => Odd ((move u z.val).F b) M) := by
    apply (IsLocallyConstant.iff_eventually_eq _).2
    intro z
    have hh := stable (he z.val) (ht' z.val z.2)
    filter_upwards [(((move_cont u b).comp continuous_subtype_val).tendsto z).eventually hh] with a ha
    exact propext (ha ((move u a.val).top b))
  have hh := hc.apply_eq_of_preconnectedSpace ⟨u.s,left_mem_Icc.mpr hy⟩ ⟨1-u.D,right_mem_Icc.mpr hy⟩
  change Odd ((move u u.s).F b) M=Odd ((move u (1-u.D)).F b) M at hh
  rw [start_move] at hh
  have hl := (carries (he (1-u.D))).mpr ((iff_of_eq hh).mp ho).live
  have hz : 0<(move u (1-u.D)).d := (he (1-u.D)).toOval.damping hb zero_lt_one hl
  simp [Shape.d,move] at hz

theorem not_odd (h : u.Base) (hw : b^2<u.width) (ht : b<u.start) : ¬Odd (u.F b) M := by
  rcases le_or_gt b 0 with hh|hh
  · exact even_low h hh hw ht
  exact even h hh hw ht

theorem signed (h : u.Base) (hw : b^2<u.width) (hf : u.F b∈U)
    (hs : (sizes (u.F b) M).2=1) : 0<tr (u.F b) M := by
  have hv := h.ends hw
  rcases lt_or_gt_of_ne (trace_ne_zero hf M hv.top hv.dm) with ht|ht
  · have hd : b<u.start := sub_neg.mp ((u.tm b).symm.trans_lt ht)
    exact (not_odd h hw hd (single hv ht hf hs)).elim
  exact ht

theorem upper (h : Ends p m n) (hf : p.make∈U)
    (hs : (sizes p.make m).2=1) : 0<tr p.make m := by
  obtain ⟨u,b,a,hu,hw,ha,_,hg,h₁,_,ht,_⟩ := standardize h hf
  have hz := signed hu hw hg.target_mem (h₁ ▸ hs)
  exact pos_of_mul_pos_right (hz.trans_eq ht) ha.le

theorem lower (h : Ends p m n) (hf : p.make∈U)
    (hs : (sizes p.make n).2=1) : tr p.make n<0 := by
  have he := upper h.opp (opp_joined hf).target_mem ((opp_sizes p n) ▸ hs)
  rw [opp_tr] at he;exact neg_pos.mp he
end Chambers.Fence.Parity