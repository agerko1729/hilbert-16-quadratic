import PorticoFair261
import SkiesWaveCubic261
import WeakSide261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Data
variable {u z w:Data} {s r:ℝ}
def Glow (u:Data):=Open u ∧ 0<score u ∧ Blank (model u)
def Visit (f:Coeff) (u:Data):=Hopf.approaches f (-model u)
lemma Colour.glow (h:Colour u):Glow u:=⟨h.1,h.2.2.2,h.blank⟩
lemma Glow.clean (h:Glow u):Hopf.Clean (model u) 0:=by
  have hr:=home h.1
  exact ⟨zero,hr.det,trace,hr.simple,hr.inf,h.2.2.2,fun _ _ h' =>h.2.2.1 ⟨_,h'.projects⟩,fun _ he hd _ => hr.unique he hd.le⟩
lemma Glow.available (h:Glow u):Hopf.available (-model u):=by
  have hi:=h.clean
  have ht:=hi.near (Hopf.cubic zero trace hi.positive (first.trans_ne h.2.1.ne'))
  have hc:Tendsto (fun g:Coeff=>(-g,(0:Plane))) (𝓝 (-model u)) (𝓝 (model u,0)):=by
    have hc:Continuous (fun g:Coeff=>(-g,(0:Plane))):=by fun_prop
    simpa only [neg_neg] using hc.tendsto (-model u)
  filter_upwards [hc.eventually ht] with g hg hpos
  have hz:vel (-g) 0=0:=by rw [Node.neg_vel,hpos.1,neg_zero]
  have ht:tr (-g) 0*Hopf.first (model u) 0<0:=by
    rw [Node.neg_tr,first];exact mul_neg_of_neg_of_pos (neg_neg_of_pos hpos.2) h.2.1
  exact (neg_U g).mp ((hg hz).2 ht).1
lemma Glow.near (h:Glow u):∀ᶠv in 𝓝 u,Glow v:=by
  obtain ⟨R,hR,hv⟩:=Hopf.weak_near zero trace h.clean.positive (first.trans_ne h.2.1.ne')
  have ht:=h.clean.capture hR
  have hi:=Limit.simple_no_circuit h.clean.simple h.clean.infinite h.2.2.2
  have hc:Continuous (fun u:Data=>(model u,(0:Plane))):=continuous.prodMk continuous_const
  filter_upwards [h.1.near,ratio.continuousAt.eventually_const_lt h.2.1,(continuous.tendsto u).eventually hi,
    (hc.tendsto u).eventually (ht.and hv)] with v hv hp hn hh
  refine ⟨hv,hp,?_,hn⟩
  rintro ⟨G,hG⟩;have he:=hh.1 _ hG
  rw [hh.2 zero trace] at he;exact he
lemma Visit.near (h:Visit f u):∀ᶠv in 𝓝 u,Visit f v:=
  (continuous.neg.tendsto u).eventually (Hopf.approaches.near h)
lemma visit_unique (h:Visit f u) (h':Visit g u):JoinedIn U f g:=
  Hopf.approaches.unique h h' (by simp [Node.neg_vel]) (by simp [Node.neg_tr])
lemma Visit.move {A:ℝ→Data} (hf:Visit f (A x)) (hxy:x≤y) (hc:ContinuousOn A (Icc x y))
    (hs:∀t∈Icc x y,Glow (A t)):Visit f (A y):=by
  let G:=fun t=> -model (A t)
  have ht:ContinuousOn G (Icc x y):=continuous.neg.comp_continuousOn hc
  apply Hopf.approaches.wall hf (isPreconnected_Icc.image G ht) _ ⟨x,⟨le_rfl,hxy⟩,rfl⟩ ⟨y,⟨hxy,le_rfl⟩,rfl⟩
  rintro g ⟨t,hh,rfl⟩
  refine ⟨by simp [G,Node.neg_vel],by simp [G,Node.neg_tr],(hs t hh).available⟩
lemma suggest {X:Type*} [TopologicalSpace X] {A:ℝ→X} {B:X→Prop}
    (h₀:B (A x)) (hc:ContinuousOn A (Icc x y)) (ho:∀a,B a→∀ᶠb in 𝓝 a,B b)
    (ht:∀t∈Ioc x y,(∃ᶠs in 𝓝[<] t,B (A s))→B (A t)):∀s∈Icc x y,B (A s):=by
  intro s hs
  by_contra hn
  let S:=Icc x y ∩ A ⁻¹' {b|B b}ᶜ
  have hb:IsOpen {b|B b}:=isOpen_iff_mem_nhds.mpr ho
  have hv:IsCompact S:=isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc hb.isClosed_compl) inter_subset_left
  obtain ⟨t,⟨h,h'⟩,hh⟩:=hv.exists_isLeast ⟨s,hs,hn⟩
  have hz:=h.1.lt_of_ne (fun he=>h' (he ▸ h₀))
  apply h' (ht t ⟨hz,h.2⟩ (Eventually.frequently ?_))
  filter_upwards [Ioo_mem_nhdsLT hz] with s hs
  by_contra hm;exact hs.2.not_ge (hh ⟨⟨hs.1.le,hs.2.le.trans h.2⟩,hm⟩)
lemma shine {A:ℝ→Data} (h₀:Glow (A x)) (hc:ContinuousOn A (Icc x y))
    (hm:∀s∈Ioc x y,Open (A s) ∧ 0<score (A s))
    (ht:∀s∈Ioc x y,(∃ᶠr in 𝓝[<] s,(0:Plane)∈(field (model (A r))).good ∧ ¬Fall (model (A r)))→Blank (model (A s))):
    ∀s∈Icc x y,Glow (A s):=
  suggest h₀ hc (fun _ h=>h.near) (fun t h hg=>⟨(hm t h).1,(hm t h).2,ht t h (hg.mono (fun _ h=>⟨good,h.2.2.1.safe zero⟩))⟩)
end Data
end Chambers.Portico
