import CrowdStrict261

/-! Local stability of the signed return test in the full
one-direction sector. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Tests (Signed right X)
open Chambers.Affine
open Offset (Raw)
variable {p : Raw} {f g : Coeff} {m : Plane}

theorem Full.near (h : Full f) (hi : ¬badInfinity f) (hs : SimpleZeros f) :
    ∀ᶠ u in 𝓝 f,Full u := by
  have he (a b : Plane) : ∃c,vel f c=0 ∧ c≠a ∧ c≠b := by
    by_contra! hh
    exact h a b (fun z hz => or_iff_not_imp_left.mpr (hh z hz))
  obtain ⟨a,ha,_⟩ := he 0 0
  obtain ⟨b,hb,hba,_⟩ := he a a
  obtain ⟨c,hc,hca,hcb⟩ := he a b
  obtain ⟨k,_,hk⟩ := Zeros.exists_bijections (leading_of_good_infinity hi) hs
  filter_upwards [hk] with u hu
  exact full_of_three (hu.1 hc) (hu.1 hb) (hu.1 ha)
    (fun hh => hcb (hu.2.1 hc hb hh)) (fun hh => hca (hu.2.1 hc ha hh))
    (fun hh => hba (hu.2.1 hb ha hh))

theorem signed (h : Oval p) (hb : 0<p.B) (hu : Full p.make) (he : vel p.make m=0)
    (hy : 0<m.2) (ht : tr p.make m≠0) : Signed (field p.make) m 1 := by
  have hh := strict h hb hu he hy ht
  constructor
  · rw [Tests.spec] at hh ⊢
    exact hh.subsingle hy
  intro G hG hs
  have ha := carries_iff.mpr ⟨G,hG,hs⟩
  rw [field_trace,one_mul]
  exact ⟨(lt_or_gt_of_ne ht).resolve_left (fun h₁ => absent h hb hu he hy h₁ ha),
    fun P x hv => by rw [one_mul];exact sub_neg.mpr (hh _ hs _ _ hv)⟩

theorem signed_push {M : Matrix2} {v : Plane} {s : ℝ} (a : Pushes M v f g)
    (h : Signed (field g) (act M m+v) s) : Signed (field f) m s := by
  let u := a.conjugacy
  have hc : ContDiff ℝ 3 u.map := by change ContDiff ℝ 3 (fun z => act M z+v);unfold act;fun_prop
  have he : (field g).trace (u.map m)=u.scale*(field f).trace m := by
    rw [field_trace,field_trace]
    change tr g (act M m+v)=1*tr f m
    rw [(a.eigenvalues m).1,one_mul]
  have ha := h.pull u hc he
  change Signed (field f) m (s*1) at ha
  rwa [mul_one] at ha

theorem signed_rev {s : ℝ} (h : Signed (field (-f)) m s) : Signed (field f) m (-s) := by
  let u := clockChange f (-1) (by norm_num)
  have hc : ContDiff ℝ 3 u.map := contDiff_id
  have he : (field ((-1:ℝ) • f)).trace (u.map m)=u.scale*(field f).trace m := by
    change (field ((-1:ℝ) • f)).trace m= -1*(field f).trace m
    rw [neg_one_smul,field_trace,field_trace,negate_trace,neg_one_mul]
  rw [←neg_one_smul ℝ f] at h
  have ha := h.pull u hc he
  change Signed (field f) m (s*(-1)) at ha
  rwa [mul_neg_one] at ha

def condition (p : Raw) := Oval p ∧ 0<p.B ∧ Full p.make
theorem mirrored (h : condition (right p)) (hz : vel p.make m=0) (hy : 0<m.2)
    (ht : tr p.make m≠0) : Signed (field p.make) m (-1) := by
  have a := Tests.map_right p
  have he : vel (right p).make (X m)=0 := by rw [←Tests.mx_formula,a.forward,Node.neg_vel,hz,neg_zero,act_zero]
  have hh := signed h.1 h.2.1 h.2.2 he hy (by rw [Tests.right_trace];exact neg_ne_zero.mpr ht)
  rw [←Tests.mx_formula] at hh
  exact signed_rev (signed_push a hh)

theorem test (h : Tests.Normal f) (hh : condition (right (Tests.unpack f))) (ht : tr f 0≠0) : Signed (field f) 0 (-1) := by
  apply signed_push h.push
  apply mirrored hh
  · rw [h.push.forward,h.zero,act_zero]
  · simpa only [act_zero,zero_add,Tests.shift] using h.pole
  rwa [(h.push.eigenvalues 0).1]
end Chambers.Fence.Crowd