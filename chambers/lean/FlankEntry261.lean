import FlankWest261
import DuplexStrong261

/-! Every mixed double in the one-direction, degree-zero, four-zero
sector enters a chart with the two selected equilibria on opposite sides. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Flank
open Chambers.Affine
open Offset (Raw)
open Wheel (tilt)
open Node.Elliptic (Usable)
variable {f : Coeff} {k l : ℕ}
abbrev Row := sourceFields 1 equalCounts

theorem partner (h : profile f=(1,2,k,l)) (hs : k+l=2) (ht : 0<tr f 0) :
    ∃n:Plane,n≠0 ∧ vel f n=0 ∧ 0<det f n := by
  have hk : (Zeros.sources f).ncard=k := congrArg (fun z => z.2.2.1) h
  have hl : (Zeros.sinks f).ncard=l := congrArg (fun z => z.2.2.2) h
  by_cases hv : 0<l
  · obtain ⟨n,hn⟩ := Set.nonempty_of_ncard_ne_zero (hl.trans_ne hv.ne')
    exact ⟨n,fun hh => ht.not_gt (hh ▸ hn.2.2),hn.1,hn.2.1⟩
  have hh : (Zeros.sources f).ncard=2 := by omega
  obtain ⟨a,b,ha,hu⟩ := ncard_eq_two.mp hh
  have ha' : a∈Zeros.sources f := by simp [hu]
  have hb' : b∈Zeros.sources f := by simp [hu]
  by_cases he : a=0
  · exact ⟨b,he ▸ ha.symm,hb'.1,hb'.2.1⟩
  exact ⟨a,he,ha'.1,ha'.2.1⟩

theorem available {x : Row} (h : profile x=(1,2,k,l)) (hs : k+l=2) :
    ∃g:Coeff,JoinedIn U x.val g ∧ Usable g ∧ vel g 0=0 ∧ 0<tr g 0 ∧ CW g 0 ∧ sizes g 0=sizes x 0 := by
  have hu := x.2.1
  have hp := x.2.2.2.1.1
  have hsource : (Zeros.sources x).ncard=k := congrArg (fun z => z.2.2.1) h
  have hsi : (Zeros.sinks x).ncard=l := congrArg (fun z => z.2.2.2) h
  have hsa : (Zeros.saddles x).ncard=2 := congrArg (fun z => z.2.1) h
  have hl : leadingTag x=0 := by rw [←(Zeros.profile_index hu).2,hsource,hsi,hsa];omega
  have hi : ¬badInfinity x := fun h => no_event hu (.inr (.inl h))
  have ho := Node.Elliptic.tilt_dense hi hl (congrArg Prod.fst h)
  have htilt : Tendsto (tilt x.val) (𝓝 0) (𝓝 x.val) :=
    by simpa only [Wheel.tilt_base] using (Wheel.tilt_cont x.val).tendsto 0
  obtain ⟨v,hg,hj,hg'⟩ := (ho.and_eventually ((htilt.eventually (Duet.Hyper.near_join hu)).and
    ((htilt.prodMk_nhds tendsto_const_nhds).eventually (Capture.mark_constant hu hp)))).exists
  have he : vel (tilt x v) 0=0 := by simp [Wheel.tilt_vel,hp]
  have hr : jac (tilt x v) 0=jac x 0 := by simp [jac,tilt]
  exact ⟨tilt x v,hj,hg,he,by rw [Wheel.tilt_trace,x.2.2.2.1.2];exact zero_lt_one,
    by unfold CW;rw [hr];exact x.2.2.2.2.1,hg' he⟩

theorem enter {x : Row} (h : profile x=(1,2,k,l)) (hs : k+l=2) (hn : sizes x 0=(2,2)) :
    ∃ (p:Raw) (m n:Plane),Tests.Split p m n ∧ p.q≠ -1 ∧ p.make∈U ∧ sizes p.make m=(2,2) ∧
      JoinedIn U x.val (-p.make) := by
  obtain ⟨f,hj,⟨A,u,g,hA,hg,hrect,hq,hgap,hpol,hlog,hmix⟩,hz,ht,hc,hsz⟩ := available h hs
  obtain ⟨n,hne,hv,hd⟩ := partner ((profile_eq (mk_eq_of_joined hj.joined_subtype)).symm.trans h) hs ht
  let p := Binest.raw g
  have he : p.make=g := Binest.make_raw hrect
  have hF : Pushes A u f p.make := by rw [he];exact hg
  let m := act A 0+u
  let r := act A n+u
  let v := Fence.opp p
  have hw : Tests.Strong v := ⟨hq,hgap,hlog,by change 1+2*g 3≠0;intro he;apply hpol;linarith only [he],hmix⟩
  have h₁ := hj.trans (hF.joined hA hj.target_mem)
  have h₂ := Fence.Parity.opp_joined h₁.target_mem
  have h₃ := orient_joined (true,false) h₂
  change JoinedIn U (- -p.make) (-v.make) at h₃
  rw [neg_neg] at h₃
  have h₄ := (Fence.Parity.opp_sizes p m).symm.trans ((hF.sizes_eq 0).symm.trans (hsz.trans hn))
  refine ⟨v,-m,-r,?_,hw.log,h₂.target_mem,h₄,h₁.trans h₃⟩
  refine hw.split (neg_pos.mpr (Fence.cw_low (hF.rotation hA hc))) ?_
    (neg_injective.ne (hF.conjugacy.map.injective.ne hne)) ?_ ?_ (congrArg Prod.snd h₄)
  · unfold v;rw [Fence.opp_tr,(hF.eigenvalues _).1];exact neg_neg_of_pos ht
  · unfold v;rw [Fence.opp_vel,hF.forward,hv,act_zero]
  unfold v;rw [Fence.opp_det,(hF.eigenvalues _).2];exact hd
end Chambers.Flank