import StressAdvance261
/-! Uniform extension of chamber paths near a possible
limiting endpoint. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Fence.Crowd.Stress
open SecPair.Base
variable {P Q : SecPair.Base} {s : Diff} {t : ℝ} {b : Bool} {f : Coeff}
def sign (b : Bool) : ℝ := if b then 1 else -1
def walk (b : Bool) (P : SecPair.Base) (s : Diff) (t : ℝ) := line P s (sign b*t)
def arrow (b : Bool) (P : SecPair.Base) (s : Diff) (t : ℝ) :=
    if b then outLink P s t else inLink P s t
def point (b : Bool) (P : SecPair.Base) := if b then twin P else P
def keeps (b : Bool) (P : SecPair.Base) := if b then Hopf.Clean P.W 0 else Hatched P.W
def state (b : Bool) (f : Coeff) (P : SecPair.Base) :=
    Panel P ∧ keeps b P ∧ Hopf.approaches f (point b P).W
def mild (b : Bool) (P : SecPair.Base) :=
    Lobe P ∧ P.r<0 ∧ 0<landing P ∧ Bench.Lit P ∧ (if b then 0<P.first else P.d<0)

theorem walk_zero : walk b P s 0=P := by rw [walk,mul_zero,start]
theorem arrow_zero : arrow b P s 0=zeroStep P (-s) := by
  cases b <;> simp [arrow,outLink,inLink,start,sec0,zeroStep]
theorem walk_cont (h : root P≠0) :
    ContinuousAt (fun z : SecPair.Base×ℝ=>walk b z.1 s z.2) (P,t) := by
  unfold walk line u' x' r' root x u r v at *;fun_prop (disch:=assumption)
theorem arrow_cont (h : root P≠0) :
    ContinuousAt (fun z : SecPair.Base×ℝ=>arrow b z.1 s z.2) (P,t) := by
  cases b <;> simp only [arrow,Bool.false_eq_true,↓reduceIte] <;>
    dsimp only [inLink,outLink,line,sec,u',x',r',root,x,u,r,v] at * <;> fun_prop (disch:=assumption)
theorem point_cont : Continuous (point b) := by
  cases b
  · exact continuous_id
  exact cont_twin
theorem cont_seat : Continuous landing := by unfold landing a SecWeak.A x r u v;fun_prop
theorem mild.near (h : mild b P) : ∀ᶠQ in 𝓝 P,mild b Q := by
  obtain ⟨w,hr,ha,hl,hf⟩:=h
  have hs : ∀ᶠQ in 𝓝 P, if b then 0<Q.first else Q.d<0 := by
    cases b
    · exact cont_trace.continuousAt.eventually_lt_const hf
    exact cont_first.continuousAt.eventually_const_lt hf
  have hu : Continuous r:=by unfold r;fun_prop
  exact w.near.and ((hu.continuousAt.eventually_lt_const hr).and
    ((cont_seat.continuousAt.eventually_const_lt ha).and ((hl.near w).and hs)))
theorem mild.root (h : mild b P) : 0<Stress.root P := by
  have hg : 0<gap P:=sub_pos.mpr h.1.definite
  linarith only [hg,gap_eq P,sq_nonneg (2*P.r-P.x)]
theorem mild.allowed (h : mild b P) (hk : keeps b P) : Hopf.available (point b P).W := by
  cases b
  · exact available h.1 h.2.2.2.2 h.2.1 h.2.2.1 h.2.2.2.1 hk
  apply Node.Elliptic.clean_available (twin_clean hk)
  rw [(twin P).value,twin_first]
  exact neg_neg_of_pos h.2.2.2.2

theorem inherits (hg : state b f Q) (hh : mild b (walk b Q s t)) (ht : 0<t)
    (hk : ∃a>0,a<1 ∧ (arrow b Q s t).useful a) : keeps b (walk b Q s t) := by
  have hp:=hg.1
  have hr:=(hp.box.root_pos hp.side).ne'
  cases b
  · have he : walk false Q s t=line Q s (-t):=by simp [walk,sign]
    rw [he] at hh ⊢
    have hv : Link (inLink Q s t) (line Q s (-t)) := ⟨hp.toLobe,hp.side,hp.seat,ht,hk,inFit _ _ _ hr,hh.1⟩
    exact hv.grows hg.2.1
  have he : walk true Q s t=line Q s t:=by simp [walk,sign]
  rw [he] at hh ⊢
  have hv : Link (outLink Q s t) Q := ⟨hh.1,hh.2.1,hh.2.2.1,ht,hk,outFit _ _ _ hr,hp.toLobe⟩
  exact clean hh.1 (transparent hh.1 hh.2.2.2.1 hh.2.1 hh.2.2.1)
    (hv.clears hp.trace hp.first hg.2.1)

theorem extend (h : mild b P) (hs : pos P s) : ∀ᶠt in 𝓝[>] (0:ℝ),∀ᶠQ in 𝓝 P,
    state b f Q → let R:=walk b Q s t
    mild b R ∧ keeps b R ∧ Hopf.approaches f (point b R).W := by
  obtain ⟨a,ha,hb,hw⟩:=Step.uniform h.1 h.2.1.ne hs.strict
  have hh : ∀ᶠz : SecPair.Base×ℝ in 𝓝 (P,0),mild b (walk b z.1 s z.2) ∧ (arrow b z.1 s z.2).useful a := by
    have h₁:=(walk_cont (s:=s) (b:=b) (t:=0) h.root.ne').tendsto
    have h₂:=(arrow_cont (s:=s) (b:=b) (t:=0) h.root.ne').tendsto
    simp only [walk_zero] at h₁
    simp only [arrow_zero] at h₂
    exact (h₁.eventually h.near).and (h₂.eventually hw)
  obtain ⟨V,hV,T,hT,hh⟩:=mem_nhds_prod_iff.mp hh
  obtain ⟨x,y,hy,ht⟩:=mem_nhds_iff_exists_Ioo_subset.mp hT
  filter_upwards [Ioo_mem_nhdsGT hy.2] with t hpos
  filter_upwards [hV] with Q hQ hg
  have hp (u) (hu : u∈Icc (0:ℝ) t) :=hh (show (Q,u)∈V×ˢ T from ⟨hQ,ht ⟨hy.1.trans_le hu.1,hu.2.trans_lt hpos.2⟩⟩)
  have he (u) (hu : u∈Icc (0:ℝ) t) : keeps b (walk b Q s u) := by
    rcases hu.1.eq_or_lt with rfl|hu'
    · rw [walk_zero];exact hg.2.1
    exact inherits hg (hp _ hu).1 hu' ⟨a,ha,hb,(hp _ hu).2⟩
  have hc : Continuous (fun u=>point b (walk b Q s u)) :=
    point_cont.comp ((line_cont Q s).comp (continuous_const.mul continuous_id))
  have hj:=right_mem_Icc.mpr hpos.1.le
  refine ⟨(hp _ hj).1,he _ hj,?_⟩
  apply Bench.go isPreconnected_Icc hc.continuousOn (fun u hu=>(hp u hu).1.allowed (he u hu)) (left_mem_Icc.mpr hpos.1.le) hj
  rw [walk_zero];exact hg.2.2
end Chambers.Fence.Crowd.Stress
