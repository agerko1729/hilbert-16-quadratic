import NodeJoin261

/-!
# Moving a vertical angular saddle in both directions

When this direction coincides with the line of finite equilibria,
the matrix at the finite node has distinct eigenvalues. The upper
right entry can therefore vary on both sides of its original value.
-/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Node.Pair
open Chambers.Affine

theorem vertical_rising {A r : Matrix2} :
    Rising (make A r) axis ↔
      A.2.1 = 0 ∧ (A.2.2+A.1.1*r.2.1)*A.2.2 < 0 := by
  simp [Rising,axis,turn,radial,ang,hom,lead4,lead5,lead11]
  intro he
  rw [he]
  ring_nf

theorem vertical_strict {A r : Matrix2} (hA : Nodal A) (hr : Shape r)
    (h : Rising (make A r) axis) :
    0 < A.2.2 ∧ 4*determinant A < (trace A)^2 := by
  obtain ⟨hb,hc⟩ := vertical_rising.mp h
  have hd : 0 < A.1.1*A.2.2 := by simpa [determinant,wedge,hb] using hA.1
  have ht := hA.2.1
  unfold trace at ht
  rcases mul_pos_iff.mp hd with ⟨hx,hy⟩|⟨hx,hy⟩
  · have hyx : A.2.2 < A.1.1 := by
      nlinarith only [mul_pos hx hr.test.1,neg_of_mul_neg_left hc hy.le]
    refine ⟨hy,?_⟩
    unfold determinant wedge trace
    rw [hb]
    nlinarith only [sq_pos_of_pos (sub_pos.mpr hyx)]
  · linarith only [hx,hy,ht]

namespace Tilt

def P (r : Matrix2) (t : ℝ) := r.1.1*t^2+r.2.1*t
def Q (r : Matrix2) (t : ℝ) := r.1.2*t^2+r.2.2*t-1
def L (A r : Matrix2) (t : ℝ) := A.1.2*P r t+A.2.2*Q r t
def entry (A r : Matrix2) (t : ℝ) := (t*L A r t-A.1.1*P r t)/Q r t
def mat (A r : Matrix2) (t : ℝ) : Matrix2 := (A.1,(entry A r t,A.2.2))
def path (A r : Matrix2) (t : ℝ) := make (mat A r t) r

theorem mat_zero {A r : Matrix2} (h : A.2.1 = 0) : mat A r 0 = A := by
  simp [mat,entry,P,Q]
  rw [←h]

theorem root (A r : Matrix2) (t : ℝ) (ht : Q r t ≠ 0) :
    hom (path A r t) (t,1) 0 = L A r t • (t,1) := by
  have hh : hom (core r) (t,1) 0 = (P r t,Q r t) := by simp [core_hom,P,Q]
  rw [path,make,SaddleForm.left_spec,hh]
  have he : entry A r t*Q r t=t*L A r t-A.1.1*P r t := div_mul_cancel₀ _ ht
  ext
  · simp [mat,act,he]; ring
  · simp [mat,act,L]

theorem mat_cont {A r : Matrix2} {t : ℝ} (ht : Q r t ≠ 0) : ContinuousAt (mat A r) t := by
  have hP : Continuous (P r) := by unfold P; fun_prop
  have hQ : Continuous (Q r) := by unfold Q; fun_prop
  have hL : Continuous (L A r) := by unfold L; fun_prop
  have he : ContinuousAt (entry A r) t :=
    ((continuousAt_id.mul hL.continuousAt).sub (continuousAt_const.mul hP.continuousAt)).div
      hQ.continuousAt ht
  exact continuousAt_const.prodMk (he.prodMk continuousAt_const)

theorem path_cont {A r : Matrix2} {t : ℝ} (ht : Q r t ≠ 0) : ContinuousAt (path A r) t := by
  have hm : Continuous (fun a : Matrix2 => make a r) := cont continuous_id continuous_const
  exact hm.continuousAt.comp (mat_cont ht)

theorem persists {A r : Matrix2} (hA : Nodal A) (hr : Shape r)
    (h : Rising (make A r) axis) (hd : 0 < delta (make A r)) :
    ∀ᶠ t : ℝ in 𝓝 0, Q r t ≠ 0 ∧ L A r t < 0 ∧ Nodal (mat A r t) ∧
      path A r t ∈ Locus 0 3 ∧ Rising (path A r t) (t,1) := by
  obtain ⟨hy,hstrict⟩ := vertical_strict hA hr h
  have hz : mat A r 0 = A := mat_zero (vertical_rising.mp h).1
  have hq : Q r 0 < 0 := by simp [Q]
  have hl : L A r 0 < 0 := by simpa [L,P,Q] using hy
  have hp : path A r 0 = make A r := by rw [path,hz]
  have hm := mat_cont (A:=A) hq.ne
  have hf := path_cont (A:=A) hq.ne
  have hQ : Continuous (Q r) := by unfold Q; fun_prop
  have hL : Continuous (L A r) := by unfold L P Q; fun_prop
  have hD : ContinuousAt (fun t => determinant (mat A r t)) 0 := by
    exact (hm.fst.fst.mul hm.snd.snd).sub (hm.fst.snd.mul hm.snd.fst)
  have hT : ContinuousAt (fun t => trace (mat A r t)) 0 := by unfold trace; fun_prop
  have hδ : ContinuousAt (fun t => delta (path A r t)) 0 := continuous_delta.continuousAt.comp hf
  have hC : Continuous (fun z : Coeff × Plane => turn z.1 z.2 * radial z.1 (z.2,0)) := by
    unfold turn radial hom
    fun_prop
  have hC' : ContinuousAt (fun t => turn (path A r t) (t,1) * radial (path A r t) ((t,1),0)) 0 :=
    hC.continuousAt.comp (hf.prodMk (continuousAt_id.prodMk continuousAt_const))
  have ht : 0 < turn (path A r 0) (0,1)*radial (path A r 0) ((0,1),0) := by rw [hp]; exact h.2.2
  have hdt : 4*determinant (mat A r 0) < (trace (mat A r 0))^2 := by rw [hz]; exact hstrict
  have h₀ : 0 < determinant (mat A r 0) := by rw [hz]; exact hA.1
  have h₁ : 0 < trace (mat A r 0) := by rw [hz]; exact hA.2.1
  have h₂ : 0 < delta (path A r 0) := by rw [hp]; exact hd
  filter_upwards [hQ.continuousAt.eventually_lt continuousAt_const hq,
    hL.continuousAt.eventually_lt continuousAt_const hl,
    continuousAt_const.eventually_lt hD h₀,
    continuousAt_const.eventually_lt hT h₁,
    (continuousAt_const.mul hD).eventually_lt (hT.pow 2) hdt,
    continuousAt_const.eventually_lt hδ h₂,
    continuousAt_const.eventually_lt hC' ht] with t ht hl' hd' htr' hn' hδ' hc'
  have hn : Nodal (mat A r t) := ⟨hd',htr',hn'.le⟩
  refine ⟨ht.ne,hl',hn,hr.three hn hδ',by simp,?_,hc'⟩
  rw [ang,root _ _ _ ht.ne]
  simp; ring

theorem small {A r : Matrix2} (hA : Nodal A) (hr : Shape r)
    (h : Rising (make A r) axis) (hd : 0 < delta (make A r)) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → Q r t ≠ 0 ∧ L A r t < 0 ∧ Nodal (mat A r t) ∧
      Rising (path A r t) (t,1) ∧ JoinedIn (Locus 0 3) (make A r) (path A r t) := by
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (persists hA hr h hd)
  refine ⟨ε,hε,?_⟩
  intro t ht
  have ht' : t ∈ Metric.ball 0 ε := by simpa [Real.dist_eq] using ht
  have hg := hB ht'
  refine ⟨hg.1,hg.2.1,hg.2.2.1,hg.2.2.2.2,?_⟩
  have hm (s : ℝ) (hs : s ∈ Icc 0 1) : s*t ∈ Metric.ball 0 ε := by
    simp only [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans_lt ht
  let F := fun s : ℝ => path A r (s*t)
  have hf : ContinuousOn F (Icc 0 1) := by
    intro s hs
    exact ((path_cont (A:=A) (hB (hm s hs)).1).comp (f := fun x : ℝ => x*t) (x:=s)
      (continuousAt_id.mul continuousAt_const)).continuousWithinAt
  apply JoinedIn.ofLine hf (by simp [F,path,mat_zero (vertical_rising.mp h).1]) (by simp [F])
  rintro _ ⟨s,hs,rfl⟩
  exact (hB (hm s hs)).2.2.2.1

end Tilt
end Chambers.Node.Pair
