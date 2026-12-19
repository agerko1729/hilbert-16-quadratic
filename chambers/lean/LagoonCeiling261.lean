import LagoonSlide261

/-! Cone confinement at a boundary with a common leading
    zero. Only in-cone zeros of the projected speed matter. -/
open Set Filter
open scoped Topology
noncomputable section
namespace Chambers.Sct.Hold.Coast
open Wheel Cut Lift
variable {P:Base} {K:Set Plane} {t:ℝ} {p:Plane}
def canopy (P:Base) (z:Space):=z.1.1-lo P*z.1.2≤z.2 ∧ z.1.1-hi P*z.1.2≤z.2
def Clear (P:Base) (t:ℝ):=∀z∈disk,z.2=0 → canopy P z → line t (hom P.W z.1 z.2)≠0
def High (P:Base):=∃B:Set Plane,IsCompact B ∧
    ∀ᶠ Q in 𝓝 P,Sectorial Q → ∀K,Guard Q.W K → closure (Wheel.inner K)⊆B
theorem closed_roof:IsClosed {z:Base×Space|canopy z.1 z.2}:=by
  have h:=cont_lo;have h':=cont_hi
  exact (isClosed_le (f:=fun z:Base×Space=>z.2.1.1-lo z.1*z.2.1.2) (by fun_prop) continuous_snd.snd).inter
    (isClosed_le (f:=fun z:Base×Space=>z.2.1.1-hi z.1*z.2.1.2) (by fun_prop) continuous_snd.snd)
theorem uplift (h:cone P p):canopy P (up p):=by
  have ht:=up_pos p
  rw [Lift.spec] at ht ⊢
  unfold canopy
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at ht ⊢
  constructor <;>linarith only [mul_le_mul_of_nonneg_left h.1 ht.le,mul_le_mul_of_nonneg_left h.2 ht.le]
theorem Clear.near (h:Clear P t):∀ᶠ u in 𝓝 t, Clear P u:=by
  apply disk_compact.eventually_forall_of_forall_eventually
  intro z hz
  by_cases he:z.2=0
  swap
  · exact (continuous_snd.snd.continuousAt.eventually_ne he).mono fun _ hn hu=>(hn hu).elim
  by_cases hc:canopy P z
  swap
  · have hh:Continuous (fun w:ℝ×Space=>(P,w.2)):=by fun_prop
    exact ((hh.tendsto (t,z)).eventually (closed_roof.isOpen_compl.eventually_mem hc)).mono fun _ hn _ hu=>(hn hu).elim
  have hh:Continuous (fun w:ℝ×Space=>line w.1 (hom P.W w.2.1 w.2.2)):=by unfold line hom;fun_prop
  exact ((hh.continuousAt (x:=(t,z))).eventually_ne (h z hz he hc)).mono fun _ hn _ _=>hn
theorem ceiling (h:Clear P t):∃b:ℝ,∀ᶠ Q in 𝓝 P,∀p:Plane,cone Q p → line t (vel Q.W p)=0 → |line t p|≤b:=by
  have cf:Continuous (fun z:(Base×ℝ)×Space=>(z.1.1,z.2)):=by fun_prop
  have hc : ∀ᶠ u:Base×ℝ in 𝓝 (P,0),∀x∈disk,canopy u.1 x → line t (hom u.1.W x.1 x.2)=0 → u.2*|line t x.1|<x.2:=by
    apply disk_compact.eventually_forall_of_forall_eventually
    intro x hx
    rcases hx.2.eq_or_lt with he|he
    · have hn : x.1≠0 := by intro e;have hh:=hx.1;simp [e,←he] at hh
      by_cases hy:canopy P x
      swap
      · exact (((cf.tendsto ((P,0),x)).eventually (closed_roof.isOpen_compl.eventually_mem hy))).mono fun _ hv hg=>(hv hg).elim
      have hj:Continuous (fun z:(Base×ℝ)×Space=>line t (hom z.1.1.W z.2.1 z.2.2)):=by
        have:=Base.contW;unfold line hom;fun_prop
      have hf:line t (hom P.W x.1 x.2)≠0:=h x hx he.symm hy
      exact ((hj.continuousAt (x:=((P,0),x))).eventually_ne hf).mono fun _ h _ e=>(h e).elim
    have hj:Continuous (fun z:(Base×ℝ)×Space=>z.1.2*|line t z.2.1|):=by unfold line;fun_prop
    have hh:0*|line t x.1|<x.2:=by rwa [zero_mul]
    exact ((hj.continuousAt (x:=((P,0),x))).eventually_lt continuousAt_snd.snd hh).mono fun _ h _ _=>h
  rw [nhds_prod_eq] at hc
  obtain ⟨A,hA,B,hB,hab⟩:=eventually_prod_iff.mp hc
  have hh:∀ᶠ s in 𝓝[>] (0:ℝ),0<s:=self_mem_nhdsWithin
  obtain ⟨s,hs,hb⟩:=(hh.and (hB.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨1/s,?_⟩
  filter_upwards [hA] with Q ha p hcon hp
  have hz:line t (hom Q.W (up p).1 (up p).2)=0:=by
    rw [Lift.spec]
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    unfold line vel hom at hp
    unfold line hom
    simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    linear_combination (Lift.speed p)⁻¹^2*hp
  have hv:s*|line t (up p).1|<(up p).2:=hab ha hb _ (up_disk p) (uplift hcon) hz
  have he:line t (up p).1=(up p).2*line t p:=by rw [Lift.spec];simp [line];ring
  rw [he,abs_mul,abs_of_pos (up_pos p)] at hv
  exact (le_div_iff₀ hs).mpr (le_of_mul_le_mul_left (by linarith only [hv]) (up_pos p))
theorem rim_bounds (h:Clear P t):∃b:ℝ,∀ᶠ Q in 𝓝 P,Sectorial Q → ∀K, Guard Q.W K → ∀p∈rim K,|line t p|≤b:=by
  obtain ⟨b,hb⟩:=ceiling h
  refine ⟨b,?_⟩
  filter_upwards [hb] with Q hb hQ K hK p hp
  have hc:Continuous (line t):=by unfold line;fun_prop
  have bound (s:ℝ) (hs:s≠0) : ∃q,|line t q|≤b ∧ s*line t p≤s*line t q:=by
    have hv :Continuous (fun x:Plane=>s*line t x):=continuous_const.mul hc
    obtain ⟨q,hq,hm⟩:=hK.compact_rim.exists_isMaxOn ⟨p,hp⟩ hv.continuousOn
    obtain ⟨z,hz,hr,he⟩:=hK.tangent hq
    have hm':IsLocalMax (fun r=>s*line t (z r)) 0:=by
      apply Eventually.of_forall
      intro r; dsimp only; rw [hz];exact hm (he r)
    have h₁:HasDerivAt (fun u=>(z u).1) (vel Q.W (z 0)).1 0 := hr.fst
    have h₂:HasDerivAt (fun u=>(z u).2) (vel Q.W (z 0)).2 0 := hr.snd
    have hd:HasDerivAt (fun r=>s*line t (z r)) (s*line t (vel Q.W (z 0))) 0 :=
      ((h₁.const_mul t).sub h₂).const_mul s
    have he:=hm'.hasDerivAt_eq_zero hd
    rw [hz] at he
    exact ⟨q,hb q (hQ.cone hK (Guard.rim_closure hq)) ((mul_eq_zero.mp he).resolve_left hs),hm hp⟩
  obtain ⟨q,hq,h₁⟩:=bound 1 one_ne_zero
  obtain ⟨y,hy,h₂⟩:=bound (-1) (by norm_num)
  rw [abs_le] at hq hy ⊢
  constructor <;> linarith only [h₁,h₂,hq.2,hy.1]

theorem confines (ht:Clear P t):High P:=by
  have hv:∀ᶠ u in 𝓝[>] t,t<u:= self_mem_nhdsWithin
  obtain ⟨u,hu,hg⟩:=(hv.and (ht.near.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨a,ha⟩:=rim_bounds ht
  obtain ⟨b,hb⟩:=rim_bounds hg
  let x:=fun z:Plane=>(z.2-z.1)/(u-t)
  let G:=fun z:Plane=>(x z,t*x z-z.1)
  let S:=G '' (Icc (-a) a ×ˢ Icc (-b) b)
  let H:=fun w:ℝ×Plane=>w.1 • w.2
  have hi:IsCompact S:=(isCompact_Icc.prod isCompact_Icc).image (show Continuous G by unfold G x;fun_prop)
  refine ⟨insert 0 (H '' (Icc 0 1 ×ˢ S)),((isCompact_Icc.prod hi).image (show Continuous H by unfold H;fun_prop)).insert _,?_⟩
  filter_upwards [ha,hb] with Q ha hb hQ K hK p hp
  rcases eq_or_ne p 0 with rfl|hn
  · exact mem_insert _ _
  obtain ⟨q,hq,r,hr,rfl⟩:=hK.chord hp hn
  have he:x (line t q,line u q)=q.1:=by
    unfold x line;dsimp
    apply (div_eq_iff (sub_pos.mpr hu).ne').mpr;ring
  have hh:q∈S:=by
    refine ⟨(line t q,line u q),⟨abs_le.mp (ha hQ _ hK _ hq),abs_le.mp (hb hQ _ hK _ hq)⟩,?_⟩
    unfold G;rw [he];ext <;> simp [line]
  exact mem_insert_of_mem _ ⟨(r,q),⟨⟨hr.1.le,hr.2⟩,hh⟩,rfl⟩
end Chambers.Sct.Hold.Coast