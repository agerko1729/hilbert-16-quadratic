import HyperNear261

/-! Axial representatives for transitions between sign sectors.
All their finite zeros are on the two coordinate axes. -/
open Set
noncomputable section
namespace Chambers.Duet.Hyper
open Chambers.Chart
variable {f : Coeff} {p q : Plane}

def large := rect (-2) 0 0 2 0 (-1) 0
def small := rect (-1/2) 0 0 (1/2) 0 (1/2) 0
def vertical (b : ℝ) := rect 1 0 0 2 (4*b) (-1) 0
def diagonal (s b : ℝ) := rect 1 (-3*s/2) (-3*b/2) (1/2) 0 (1/2) 0

theorem as_nodes (hc : Form f) (hp : vel f p = 0 ∧ 0 < det f p ∧ 0 < tr f p ∧ 4*det f p ≤ tr f p^2)
    (hq : vel f q = 0 ∧ 0 < det f q ∧ tr f q < 0 ∧ 4*det f q ≤ tr f q^2)
    (he : ∀ z, vel f z = 0 → 0 ≤ det f z → z = p ∨ z = q) : Tilt.Nodes f p q := by
  have h : Pair f p q := ⟨⟨hp.1,hp.2.1,hp.2.2.1⟩,⟨hq.1,hq.2.1,hq.2.2.1⟩,
    fun z hz hn hm => lt_of_not_ge fun hd => (he z hz hd).elim hn hm⟩
  refine ⟨h,?_,hc⟩
  intro z hz
  rcases lt_or_ge (det f z) 0 with hd|hd
  · linarith only [hd,sq_nonneg (tr f z)]
  rcases he _ hz hd with rfl|rfl
  · exact hp.2.2.2
  exact hq.2.2.2

private theorem options {x : ℝ} (h : x^2 = 1) : x = 1 ∨ x = -1 := by
  have he : (x-1)*(x+1)=0 := by nlinarith only [h]
  exact (mul_eq_zero.mp he).imp (fun h => by linarith only [h]) (fun h => by linarith only [h])

theorem easy_large : Tilt.Nodes large R L := by
  unfold large R L
  apply as_nodes (by norm_num [rect_form])
    (by norm_num [rect_vel,rect_det,rect_tr,Prod.ext_iff])
    (by norm_num [rect_vel,rect_det,rect_tr,Prod.ext_iff])
  rintro ⟨x,y⟩ h _
  rw [rect_vel] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp at hx hy
  rcases hy with rfl|rfl
  · nlinarith only [hx,sq_nonneg y]
  rcases options (x:=x) (by nlinarith only [hx]) with rfl|rfl <;> simp

theorem easy_small : Tilt.Nodes small R L := by
  unfold small R L
  apply as_nodes (by norm_num [rect_form])
    (by norm_num [rect_vel,rect_det,rect_tr,Prod.ext_iff])
    (by norm_num [rect_vel,rect_det,rect_tr,Prod.ext_iff])
  rintro ⟨x,y⟩ h hd
  rw [rect_vel] at h
  rw [rect_det] at hd
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp at hx hy hd
  rcases hy with rfl|rfl
  · nlinarith only [hx,hd]
  rcases options (x:=x) (by nlinarith only [hx]) with rfl|rfl <;> simp

theorem vertical_marks (b : ℝ) (hb : b = 1 ∨ b = -1) : Tilt.Nodes (vertical b) (0,b) (0,-b) := by
  unfold vertical
  apply as_nodes (by norm_num [rect_form])
    (by rcases hb with rfl|rfl <;> norm_num [rect_vel,rect_det,rect_tr,Prod.ext_iff])
    (by rcases hb with rfl|rfl <;> norm_num [rect_vel,rect_det,rect_tr,Prod.ext_iff])
  rintro ⟨x,y⟩ h _
  rw [rect_vel] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  simp at hx hy
  rcases hy with rfl|rfl
  · rcases options (x:=y) (by nlinarith only [hx]) with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num
  nlinarith only [hx,sq_nonneg x]

theorem diagonal_marks {b s : ℝ} (hs : s^2=1) (hb : b^2=1) {z : Plane}
    (he : vel (diagonal s b) z = 0) (hd : 0 ≤ det (diagonal s b) z) :
    z = (2*s,0) ∨ z = (0,b) := by
  obtain ⟨x,y⟩ := z
  rw [diagonal,rect_vel] at he
  rw [diagonal,rect_det] at hd
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp at hx hy hd
  rcases hy with rfl|rfl
  · have h' : (y-b)*(y-2*b)=0 := by nlinarith only [hx,hb]
    rcases mul_eq_zero.mp h' with h'|h'
    · exact .inr (Prod.ext rfl (sub_eq_zero.mp h'))
    rw [sub_eq_zero.mp h'] at hd
    nlinarith only [hd,hb]
  have h' : (x-s)*(x-2*s)=0 := by nlinarith only [hx,hs]
  rcases mul_eq_zero.mp h' with h'|h'
  · rw [sub_eq_zero.mp h'] at hd
    nlinarith only [hd,hs]
  exact .inl (Prod.ext (sub_eq_zero.mp h') rfl)

theorem diagonal_plus (b : ℝ) (hb : b = 1 ∨ b = -1) : Tilt.Nodes (diagonal 1 b) (2,0) (0,b) := by
  apply as_nodes (by norm_num [diagonal,rect_form])
    (by norm_num [diagonal,rect_vel,rect_det,rect_tr,Prod.ext_iff])
    (by rcases hb with rfl|rfl <;> norm_num [diagonal,rect_vel,rect_det,rect_tr,Prod.ext_iff])
  intro z hv hd
  simpa using diagonal_marks (by norm_num) (by rcases hb with rfl|rfl <;> norm_num) hv hd

theorem diagonal_minus (b : ℝ) (hb : b = 1 ∨ b = -1) : Tilt.Nodes (diagonal (-1) b) (0,b) (-2,0) := by
  apply as_nodes (by norm_num [diagonal,rect_form])
    (by rcases hb with rfl|rfl <;> norm_num [diagonal,rect_vel,rect_det,rect_tr,Prod.ext_iff])
    (by norm_num [diagonal,rect_vel,rect_det,rect_tr,Prod.ext_iff])
  intro z hv hd
  simpa using (diagonal_marks (by norm_num) (by rcases hb with rfl|rfl <;> norm_num) hv hd).symm

end Chambers.Duet.Hyper
