import CrowdCool261
import TraceFrame261
import DuplexReach261

/-! Changes of frame and constant changes of clock
on the marked two-Hopf wall. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd
open Chambers.Affine TraceWall
variable {t d e : ℝ} {f : Coeff} {m n : Plane} {x y : TraceWall.S}

theorem fair_clock (h : Fair f) (ht : t≠0) : Fair (t • f) := by
  have hc := (show Continuous (fun g : Coeff => t⁻¹ • g) by fun_prop).tendsto (t • f)
  rw [inv_smul_smul₀ ht] at hc
  filter_upwards [hc.eventually h] with g hg he
  apply (scale_U (inv_ne_zero ht) g).mp (hg ?_)
  intro hn
  have ha := scale_badFinite ht hn
  rw [smul_inv_smul₀ ht] at ha
  exact he ha

theorem at_clock (h : TraceWall.At f m d) (ht : 0<t) : TraceWall.At (t • f) m d := by
  refine ⟨?_,?_,?_,h.ne⟩
  · rw [vel,smul_hom,show hom f m 1=0 from h.zero,smul_zero]
  · rw [smul_tr,mul_left_comm];exact mul_nonneg ht.le h.sign
  rw [smul_det];exact mul_pos (sq_pos_of_pos ht) h.pos

theorem wall_clock (h : TraceWall.Wall f m n d e) (ht : 0<t) : TraceWall.Wall (t • f) m n d e := by
  have hi : ¬badInfinity (t • f) := by
    intro he
    have hh := scale_badInfinity t⁻¹ he
    rw [inv_smul_smul₀ ht.ne'] at hh
    exact h.infinity hh
  refine ⟨scaled ht.ne' h.simple,hi,fair_clock h.fair ht.ne',at_clock h.first ht,at_clock h.other ht,h.distinct,?_⟩
  rintro z ⟨hz,hd,hu⟩
  rw [vel,smul_hom,smul_eq_zero] at hz
  rw [smul_det] at hd
  rw [smul_tr,mul_eq_zero] at hu
  exact h.weak z ⟨hz.resolve_left ht.ne',pos_of_mul_pos_right hd (sq_nonneg _),hu.resolve_left ht.ne'⟩

def clock (t : ℝ) (x : TraceWall.S) : TraceWall.S := (t • reflect x.1,flipY x.2.1,flipY x.2.2)
theorem clock_mem (hx : x∈locus d e) (ht : 0<t) : clock t x∈locus d e := by
  change TraceWall.Wall x.1 x.2.1 x.2.2 d e at hx
  have h := hx.push (mirror_push x.1)
  simp only [mirror2_apply,add_zero] at h
  exact wall_clock h ht
theorem joined_clock (h : JoinedIn (locus d e) x y) (ht : 0<t) :
    JoinedIn (locus d e) (clock t x) (clock t y) := by
  have hc : Continuous (clock t) := by
    unfold clock
    apply Continuous.prodMk
    · exact (continuous_const : Continuous (fun _ : TraceWall.S => t)).smul
        (reflect_cont.comp (continuous_fst : Continuous (fun x : TraceWall.S => x.1)))
    unfold flipY;fun_prop
  apply (h.map hc.continuousOn).mono
  rintro _ ⟨v,hv,rfl⟩
  exact clock_mem hv ht

def antipode (x : TraceWall.S) : TraceWall.S :=
  (change (-Id2) 0 (-x.1),-x.2.2,-x.2.1)
theorem antipode_eq (p : Offset.Raw) (m n : Plane) :
    antipode (p.make,m,n)=((opp p).make,-n,-m) := by
  have h := opp_frame p
  rw [neg_one_smul] at h
  simp [antipode,(change_spec _ _ _ h.nonsingular).unique h]

theorem joined_antipode (h : JoinedIn (locus d e) x y) :
    JoinedIn (locus (-e) (-d)) (antipode x) (antipode y) := by
  have hd : determinant (-Id2)≠0 := by norm_num [determinant,wedge,Id2]
  have hc : Continuous antipode :=
    (change_cont continuous_const continuous_const continuous_fst.neg (fun _=>hd)).prodMk
      (continuous_snd.snd.neg.prodMk continuous_snd.fst.neg)
  apply (h.map hc.continuousOn).mono
  rintro _ ⟨⟨f,m,n⟩,hv,rfl⟩
  change TraceWall.Wall f m n d e at hv
  have he := hv.rev.swap.push (change_spec (-Id2) 0 (-f) hd)
  have hneg (x : Plane) : act (-Id2) x+0= -x := by ext <;> simp [act,Id2]
  rw [hneg,hneg] at he
  exact he

theorem Both.opp {p : Offset.Raw} (h : Both p m n) : Both (Fence.opp p) (-n) (-m) :=
  ⟨h.toOval.opp,h.full.opp,simple_opp h.simple,lower_at h.bot,lower_at h.top,neg_pos.mpr h.loY,neg_neg_of_pos h.hiY⟩

end Chambers.Fence.Crowd
