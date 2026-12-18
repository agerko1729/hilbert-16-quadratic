import Angle261

/-! A focal zero persists and gives a uniform angular speed estimate
at all nearby moving points. The real part may be zero. -/
open Filter Set Function
open scoped Topology
noncomputable section
namespace Chambers.Angle
open FourCycles (wedge)
open Local (square square_pos)

def focus (f : Coeff) (p : Space) : Prop :=
  p ∈ Limit.fixed f ∧ 0 < p.2 ∧ (tr f (affine p))^2 < 4*det f (affine p)

def spin (g : Coeff) (q : Space) (m u : Plane) :=
  q.2 / 2 * ((field g).rotation (affine q) u + (field g).rotation m u)

theorem spin_cont {x : (Coeff × Space) × Plane} {u : Plane} (h : 0 < x.1.2.2) :
    ContinuousAt (fun y : ((Coeff × Space) × Plane) × Plane =>
      spin y.1.1.1 y.1.1.2 y.1.2 y.2) (x,u) := by
  unfold spin field FourCycles.Field.rotation FourCycles.Poly.tangent
    FourCycles.Poly.dx FourCycles.Poly.dy affine
  fun_prop (disch := positivity)

theorem spin_scale (g : Coeff) (q : Space) (m u : Plane) (r : ℝ) :
    spin g q m (r • u) = r^2 * spin g q m u := by
  simp only [spin,FourCycles.Field.rotation,FourCycles.Poly.tangent,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

theorem spin_secant (g : Coeff) (q : Space) (m : Plane) (hm : vel g m = 0) :
    spin g q m (affine q-m) = wedge (affine q-m) (q.2 • vel g (affine q)) := by
  rw [← field_eval] at hm ⊢
  have h₁ := (field g).X.secant (affine q) m
  have h₂ := (field g).Y.secant (affine q) m
  have x : (field g).X.eval m = 0 := congrArg Prod.fst hm
  have y : (field g).Y.eval m = 0 := congrArg Prod.snd hm
  rw [x,sub_zero] at h₁
  rw [y,sub_zero] at h₂
  simp only [wedge,spin,FourCycles.Field.rotation,FourCycles.Field.eval,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linear_combination q.2/2*((affine q-m).1*h₂-(affine q-m).2*h₁)

variable {f : Coeff} {p : Space}

theorem focus.good (h : focus f p) : affine p ∈ (field f).good := by
  have hv := (finite_zero h.2.1.ne' h.1.2).2
  exact ⟨by rw [field_eval,hv],by rw [field_trace,field_det]; exact h.2.2⟩

theorem focus.spin_ne (h : focus f p) {u : Plane} (hu : u ≠ 0) :
    spin f p (affine p) u ≠ 0 := by
  have he := FourCycles.good_rotation h.good hu
  have hr : (field f).rotation (affine p) u ≠ 0 := right_ne_zero_of_mul he.ne'
  have heq : spin f p (affine p) u = p.2 * (field f).rotation (affine p) u := by
    unfold spin; ring
  rw [heq]
  exact mul_ne_zero h.2.1.ne' hr

theorem focus.spin_bound (h : focus f p) : ∃ C > (0:ℝ),
    ∀ᶠ x in 𝓝 ((f,p),affine p), ∀ u : Plane, u ≠ 0 →
      C * square u < |spin x.1.1 x.1.2 x.2 u| := by
  let S := Metric.sphere (0:Plane) 1
  have hs : IsCompact S := isCompact_sphere _ _
  have hn (u : Plane) (hu : u ∈ S) : u ≠ 0 := by rintro rfl; simp [S] at hu
  have hc : Continuous (fun u => |spin f p (affine p) u|) := by
    unfold spin FourCycles.Field.rotation FourCycles.Poly.tangent
    fun_prop
  have hd : Continuous square := by unfold square; fun_prop
  have he : S.Nonempty := by
    obtain ⟨v,hv,_⟩ := Limit.unit_root f
    exact ⟨v,hv⟩
  obtain ⟨u,hu,hmin⟩ := hs.exists_isMinOn he (hc.continuousOn.div hd.continuousOn
    (fun u hu => (square_pos (hn u hu)).ne'))
  have hu' : 0 < |spin f p (affine p) u| / square u :=
    div_pos (abs_pos.mpr (h.spin_ne (hn u hu))) (square_pos (hn u hu))
  obtain ⟨C,hC,hC'⟩ := exists_between hu'
  refine ⟨C,hC,?_⟩
  have hev : ∀ᶠ x in 𝓝 ((f,p),affine p), ∀ v ∈ S, C * square v < |spin x.1.1 x.1.2 x.2 v| := by
    apply hs.eventually_forall_of_forall_eventually
    intro v hv
    have hp := (lt_div_iff₀ (square_pos (hn v hv))).mp (hC'.trans_le (hmin hv))
    exact (continuousAt_const.mul (hd.continuousAt.comp continuousAt_snd)).eventually_lt
      (spin_cont (x:=((f,p),affine p)) (u:=v) h.2.1).abs hp
  filter_upwards [hev] with x hx v hv
  let r := ‖v‖⁻¹
  have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr hv)
  have he := hx (r • v) (by simp [S,r,norm_smul,hv])
  have hs : square (r • v) = r^2 * square v := by simp [square]; ring
  rw [hs,spin_scale,abs_mul,abs_of_pos (sq_pos_of_pos hr),mul_left_comm] at he
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos hr)).mp he

theorem focus.near (h : focus f p) :
    ∃ (C : ℝ) (m : Coeff → Plane) (N : Set Coeff) (S : Set Space), 0 < C ∧
      N ∈ 𝓝 f ∧ S ∈ 𝓝 p ∧ ∀ g ∈ N, ∀ q ∈ S, 0 < q.2 ∧ vel g (m g) = 0 ∧
        (vel g (affine q) ≠ 0 → C < |wedge (affine q - m g) (q.2 • vel g (affine q)) /
          square (affine q - m g)|) := by
  have hv := (finite_zero h.2.1.ne' h.1.2).2
  have hd := FourCycles.good_det h.good
  rw [field_det] at hd
  obtain ⟨m,hm⟩ := Zeros.branch_exists hv hd.ne'
  obtain ⟨C,hC,hb⟩ := h.spin_bound
  have hj : Tendsto (fun x : Coeff × Space => (x,m x.1)) (𝓝 (f,p)) (𝓝 ((f,p),affine p)) := by
    rw [← hm.start]
    exact tendsto_id.prodMk_nhds (hm.continuous.tendsto.comp (continuous_fst.tendsto _))
  have hp : ∀ᶠ x in 𝓝 (f,p), 0 < x.2.2 :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.eventually (eventually_gt_nhds h.2.1)
  obtain ⟨N,hN,S,hS,he⟩ := mem_nhds_prod_iff.mp
    (hp.and (((continuous_fst.tendsto _).eventually hm.solves).and (hj.eventually hb)))
  refine ⟨C,m,N,S,hC,hN,hS,fun g hg q hq => ?_⟩
  obtain ⟨hw,hv,hh⟩ := he (show (g,q) ∈ N ×ˢ S from ⟨hg,hq⟩)
  refine ⟨hw,hv,fun hn => ?_⟩
  have hu : affine q - m g ≠ 0 := sub_ne_zero.mpr (fun e => hn (e.symm ▸ hv))
  rw [abs_div,abs_of_pos (square_pos hu),lt_div_iff₀ (square_pos hu),← spin_secant g q (m g) hv]
  exact hh _ hu

end Chambers.Angle
