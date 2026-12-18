import BautinPositive261

/-! When all finite zeros have positive index, a saddle network
with no first-side flight yields a flight in exchanged units. -/
open Set Function Filter Relation
open scoped Topology
noncomputable section
namespace Chambers.Bautin.Sky
open Chambers.Affine
open FourCycles (Params)
variable {f h : Coeff} {p : Params} {v : Space}

def Pure (f : Coeff) := ∀ t, vel f t=0 → 0<det f t

theorem Pure.pull {L : Matrix2} {a : Plane} (e : Pushes L a f h) (hh : Pure h) : Pure f :=
  fun t ht => (e.eigenvalues t).2 ▸ hh (act L t+a) (by rw [e.forward,ht,act_zero])

theorem Pure.scale (hf : Pure f) {s : ℝ} (hs : s≠0) : Pure (s • f) := by
  intro x hx
  rw [smul_det]
  exact mul_pos (sq_pos_of_ne_zero hs) (hf x (by simpa [vel,smul_hom,hs] using hx))

theorem Pure.boundary (hf : Pure f) (hv : saddle f v) : v.2=0 := by
  rcases hv.2.2 with ⟨hw,hh⟩|hh
  · exact ((hf _ (finite_zero hw.ne' hv.2.1).2).not_gt hh).elim
  exact hh.1

theorem pure_canonical {a : Plane} (ht : BautinBands.T a.1 a.2<0) : Pure (F a) := by
  intro x hx
  by_cases he : x=0
  · rw [he,(origin a).2.2.1];norm_num
  have hh := mul_neg_of_neg_of_pos ht (sq_pos he)
  rw [planted_T hx he] at hh
  rw [planted_det hx he]
  nlinarith only [hh,sq_nonneg x.1]

def exchange (p : Params) : Matrix2 := ((-1/p.A,0),(0,-1/p.A))

theorem exchange_push (h : p.saddleRange) :
    Pushes (exchange p) 0 ((-1/p.A) • model p) (model p.flipped) := by
  have ha := h.1.ne'
  have hq := h.2.2.2
  constructor
  · simp [exchange,determinant,wedge,ha]
  intro z
  simp only [ext_apply,pairH,smul_zero,add_zero,smul_hom]
  ext <;> simp [exchange,Params.flipped,model,act,hom] <;> field_simp
  ring

theorem Upper.mirror (hu : Upper p) (h : p.saddleRange) (hf : Pure (model p)) : Upper p.flipped := by
  have hk := hu.positive
  have ht := h.1
  have hm := Pure.pull (exchange_push h).inverse (hf.scale (by simp [ht.ne']))
  refine ⟨hk,hu.upper,?_,hu.endneg,fun _ he _ => hm.boundary he⟩
  unfold g Params.flipped
  positivity

theorem exchange_knot (h : p.saddleRange) (hv : v∈disk) (he : v.2=0) :
    Projective.project (extFrame (exchange p) 0) v= -v := by
  let B := extFrame (exchange p) 0
  have heq : B v=(-1/p.A) • v := by
    unfold B
    rw [ext_apply]
    ext <;> simp [act,exchange,he]
  have hd := ((Projective.disk_iff v).mp hv).1
  have hr : Projective.rate B v=1/p.A := by
    unfold Projective.rate
    rw [heq,Projective.dot_both,hd,mul_one,Real.sqrt_sq_eq_abs,abs_of_neg (by exact div_neg_of_neg_of_pos (by norm_num) h.1)]
    ring
  change (Projective.rate B v)⁻¹ • B v= -v
  rw [hr,heq,smul_smul,show (1/p.A)⁻¹*(-1/p.A)= -1 by have := h.1;field_simp,neg_one_smul]

theorem network_at {x : Space} (hx : TransGen (edge f) x x) : ∃ N : Network f, x∈N.knots := by
  let V := {a | TransGen (edge f) x a ∧ TransGen (edge f) a x}
  have lift {a b : Space} (h : TransGen (edge f) a b) (ha : a∈V) (hb : b∈V) :
      TransGen (graphOn f V) a b := by
    induction h with
    | single h => exact .single ⟨ha,hb,h⟩
    | @tail b c h e ih =>
      have hv : b∈V := ⟨ha.1.trans h,(TransGen.single e).trans hb.2⟩
      exact (ih hv).tail ⟨hv,hb,e⟩
  exact ⟨⟨V,⟨x,hx,hx⟩,fun _ ha _ hb => lift (ha.2.trans hb.1) ha hb⟩,hx,hx⟩

theorem mirrored (h : p.saddleRange) {N : Network (model p)} (hv : v∈N.knots) (he : v.2=0) :
    ∃ M : Network (model p.flipped), -v∈M.knots := by
  have h₁ : TransGen (edge (model p)) v v := TransGen.mono (fun _ _ e => e.2.2) _ _ (N.go _ hv _ hv)
  have h₂ : TransGen (edge ((-1/p.A) • model p)) v v := by
    rw [show -1/p.A=(1/p.A)*(-1) by ring,mul_smul]
    exact TransGen.mono (fun _ _ e => scale_edge (one_div_pos.mpr h.1) e) _ _ (reverse_chain h₁)
  let B := Projective.project (extFrame (exchange p) 0)
  have h₃ : TransGen (edge (model p.flipped)) (B v) (B v) :=
    h₂.lift B (fun _ _ he => (exchange_push h).orbital.carry_edge he)
  rw [show B v= -v from exchange_knot h (N.isSaddle hv).1 he] at h₃
  exact network_at h₃

theorem Upper.flight (h : Upper p) {N : Network (model p)} (ha : west∈N.knots) : Nonempty (Flight p) := by
  obtain ⟨b,z,hb,e,hz⟩ := h.connect ha
  exact ⟨⟨h,b,hb,z,e.toArc,fun t => (hz t).1,fun t => (hz t).2⟩⟩

theorem Upper.opposite (hu : Upper p) (h : p.saddleRange) (ht : p.θ≠0) (hm : Mismatch p)
    (hf : Pure (model p)) (he : circuit (model p)) : Nonempty (Flight p.flipped) := by
  have hu' := hu.mirror h hf
  obtain ⟨N⟩ := network_of_circuit he
  obtain ⟨v,hv⟩ := N.inhabit
  have he := hf.boundary (N.isSaddle hv)
  have hn : west∉N.knots := by
    intro ha
    obtain ⟨u⟩ := hu.flight ha
    exact u.impossible h ht hm
  obtain ⟨M,hM⟩ := mirrored h hv he
  apply hu'.flight (N:=M)
  rcases lt_trichotomy v.1.2 0 with hl|hl|hl
  · exact hu'.west_of_north hM ⟨by simp [he],neg_pos.mpr hl,M.isSaddle hM⟩
  · rcases yaxis v (N.isSaddle hv).1 he hl with rfl|rfl
    · exact (hn hv).elim
    simpa [east,west] using hM
  exact (hn (hu.west_of_north hv ⟨he,hl,N.isSaddle hv⟩)).elim
end Chambers.Bautin.Sky
