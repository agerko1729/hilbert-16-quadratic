import DuplexDetune261

/-! A direct secant normalization with positive ordered sense.
The second basis vector is the homogeneous image of the first. -/
open Set
noncomputable section
namespace Chambers.Twin.Adapt
open Chambers.Affine Wheel
open Duet (L R)
variable {f g : Coeff} {p q : Plane}

theorem extract (hp : L ∈ Chart.marks f) (hq : R ∈ Chart.marks f) (hz : f 3 = 0) (hv : 0 < f 9) :
    ∃ a : Pair, ∃ e, a.Good ∧ f = a.form e := by
  have ha : vel f L = 0 := hp.1
  have hb : vel f R = 0 := hq.1
  simp [vel,hom,L,R,hz,Prod.ext_iff] at ha hb
  have h0 : f 0 = 0 := by linarith only [ha.1,hb.1]
  have h1 : f 1 = 0 := by linarith only [ha.1,hb.1]
  have h6 : f 6 = -f 9 := by linarith only [ha.2,hb.2]
  have h7 : f 7 = 0 := by linarith only [ha.2,hb.2]
  have hx := hp.2
  have hy := hq.2
  simp [det,L,R,hz,h1,h7] at hx hy
  have hx' : 0 < f 2-f 4 := pos_of_mul_pos_left (by linarith only [hx]) hv.le
  have hy' : f 2+f 4 < 0 := neg_of_mul_neg_left (by linarith only [hy]) hv.le
  have h4 : 0 < -f 4 := by linarith only [hx',hy']
  let a : Pair := ⟨-f 4,f 9,f 2/(-f 4),f 5/(-f 4),f 10,f 11⟩
  have hρ : a.ρ^2 < 1 := by
    have he : a.ρ < 1 := (div_lt_one h4).2 (by linarith only [hy'])
    have ht : -1 < a.ρ := (lt_div_iff₀ h4).2 (by linarith only [hx'])
    linarith only [mul_pos (sub_pos.mpr he) (sub_pos.mpr ht)]
  have he : f = a.form (f 8) := by
    funext i; fin_cases i <;> simp [a,Pair.form,h0,h1,h6,h7,hz]
    all_goals field_simp [neg_ne_zero.mp h4.ne']
  exact ⟨a,f 8,⟨h4,hv,hρ⟩,he⟩

def span (p q : Plane) := (1/2:ℝ) • (p-q)
def mid (p q : Plane) := (1/2:ℝ) • (p+q)
def axes (f : Coeff) (p q : Plane) : Matrix2 := (span p q,hom f (span p q) 0)

theorem tangent (hp : vel f p=0) (hq : vel f q=0) :
    act (jac f p) (span p q)=(2:ℝ) • hom f (span p q) 0 := by
  have hh : act (jac f p) (span p q) = (2:ℝ) • hom f (span p q) 0 + (1/2:ℝ) • (vel f p-vel f q) := by
    ext <;> simp [span,act,jac,hom,vel] <;> ring
  simpa [hp,hq] using hh

theorem positive (hm : Tests.At f p) (hs : 0<Network.sense f p) (hn : vel f q=0) (he : p≠q) :
    0<determinant (axes f p q) := by
  have hd : span p q≠0 := smul_ne_zero (by norm_num) (sub_ne_zero.mpr he)
  have hf : Node.Focus (jac f p) := by
    rw [Node.Focus,trace_jac,determinant_jac]
    simpa only [field_trace,field_det] using (Duplex.good hm).2
  have ht := pos_of_mul_pos_right (hf.sign hd) hs.le
  change 0<wedge (span p q) (act (jac f p) (span p q)) at ht
  rw [tangent hm.zero hn,wedge_scale₂] at ht
  exact pos_of_mul_pos_right ht (by norm_num)

theorem p_point (f : Coeff) (p q : Plane) : act (axes f p q) R + mid p q=p := by
  ext <;> simp [axes,R,mid,span,act] <;> ring
theorem q_point (f : Coeff) (p q : Plane) : act (axes f p q) L + mid p q=q := by
  ext <;> simp [axes,L,mid,span,act] <;> ring

theorem normalize (hm : Tests.At f p) (hs : 0<Network.sense f p)
    (hn : q∈Chart.marks f) (he : p≠q) :
    ∃ a : Pair,∃ e,a.Good ∧ Pushes (axes f p q) (mid p q) (a.form e) f := by
  let M := axes f p q
  let u := mid p q
  have hd := positive hm hs hn.1 he
  let g := change (inv M) (-act (inv M) u) f
  have hj := (change_spec (inv M) (-act (inv M) u) f (det_inv_pos hd).ne').inverse
  have hh : Pushes M u g f := by
    have hv : inv (inv M)=M := calc
      _ = compose (inv (inv M)) (compose (inv M) M) := by rw [inv_comp M hd.ne',comp_id]
      _ = M := by rw [←associate,inv_comp _ (det_inv_pos hd).ne',id_comp]
    simpa only [hv,act_neg,act_inv M u hd.ne',neg_neg,g] using hj
  have hp : act M R+u=p := p_point _ _ _
  have hq : act M L+u=q := q_point _ _ _
  have ho : L∈Chart.marks g :=
    ⟨(frame_zeros hh _).mp (hq.symm ▸ hn.1),by rw [←(hh.eigenvalues _).2,hq];exact hn.2⟩
  have hu : R∈Chart.marks g :=
    ⟨(frame_zeros hh _).mp (hp.symm ▸ hm.zero),by rw [←(hh.eigenvalues _).2,hp];exact hm.det⟩
  have hr : act M (hom g R 0)=act M (0,1) := by
    rw [←hh.boundary]
    simp [M,R,axes,act]
  have ht := congrArg (act (inv M)) hr
  rw [inv_act _ _ hh.nonsingular,inv_act _ _ hh.nonsingular] at ht
  simp [R,hom,Prod.ext_iff] at ht
  obtain ⟨a,e,h₁,h₂⟩ := extract ho hu ht.1 (by rw [ht.2];exact zero_lt_one)
  exact ⟨a,e,h₁,h₂ ▸ hh⟩
end Chambers.Twin.Adapt
