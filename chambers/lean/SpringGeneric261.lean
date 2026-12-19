import SpringBorder261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Rock.Spring
open Offset (Raw)
open FourCycles Confinement One.Stable Ascend
open Ascend.Basin.Peak (tail tail_le)
open Ascend.Basin.Vale (passes passage pace)
open Surge.Fold (Book point)
open Surge.Fold.Book (W V)
open Ascend.Basin.Shove (Key)
variable {f:Coeff} {p:Raw} {m:Plane} {G:Set Plane} {x y s t M N:ℝ} {v:Key}
def base (p:Raw) (M:ℝ):Plane:=(eqX p M,M)
def tip (p:Raw) (M N:ℝ):=slide p N (reserve p M N)
theorem rotates (p:Raw) (M N t:ℝ):tip (slide p M t) M N=slide (tip p M N) M t:=by
  unfold tip
  rw [show reserve (slide p M t) M N=reserve p M N by unfold reserve;rw [anchor];rfl]
  simp [slide];constructor <;>ring
theorem reshape (p:Raw) (M t:ℝ):det (line p M t) (base p M)=det p.make (base p M)+t*(p.B*M):=by
  simp [line,slide,Raw.make,det,base];ring
def Stout (p:Raw) (M N:ℝ):=det (tip p M N).make (base p M)≠0
theorem Family.frequent (h:Family p M N):∃ᶠ t in 𝓝 (0:ℝ),Stout (slide p M t) M N:=by
  by_cases he:Stout p M N
  · intro hn
    exact hn.self_of_nhds (by simpa using he)
  have hj:det (tip p M N).make (base p M)=0:=not_ne_iff.mp he
  have hv:∀ᶠ t in 𝓝[>] (0:ℝ),Stout (slide p M t) M N:=by
    filter_upwards [self_mem_nhdsWithin] with t ht
    unfold Stout
    rw [rotates]
    change det (line (tip p M N) M t) (base (tip p M N) M)≠0
    rw [reshape,show base (tip p M N) M=base p M from rfl,hj,zero_add]
    exact mul_ne_zero ht.ne' (mul_ne_zero h.law.nz h.law.pos.ne')
  exact hv.frequently.filter_mono nhdsWithin_le_nhds
theorem Family.shifts (h:Family p M N):∀ᶠt in 𝓝 (0:ℝ),Family (slide p M t) M N:=by
  rcases h with ⟨b,hb,rfl,rfl,rfl⟩|⟨b,hb,hs,rfl⟩
  · refine .of_forall fun t=>?_
    let c:Params:={b with e:=b.e-t*1,j:=b.j+t*1*b.A}
    exact .inl ⟨c,⟨hb.pos,hb.left,hb.right,hb.theta⟩,rfl,rfl,rfl⟩
  let a:=fun t:ℝ=>({b with e:=b.e-t*(-1),j:=b.j+t*(-1)*M}:DoubleParams)
  have hk (t:ℝ):slide (Rock.pos b) M t=Rock.pos (a t):=rfl
  have h₀:a 0=b:=by simp [a]
  have ha (X:ℝ):Continuous (fun t:ℝ=>(a t).R X):=by
    simp only [←neutralp,←hk]
    exact varying ..
  have hv:∀ᶠt in 𝓝 (0:ℝ),sides (a t) M N:=by
    rcases hs with ⟨he,hh,hg⟩|⟨he,hh,hg⟩
    · have ht:Continuous (fun t:ℝ=>(a t).V):=((ha b.K).neg.div_const (b.K-1))
      exact (ht.continuousAt.eventually_lt_const (show (a 0).V<0 from h₀.symm ▸ hg)).mono fun _ hu=>.inl ⟨he,hh,hu⟩
    have ht:Continuous (fun t:ℝ=>(a t).U):=((ha 1).div_const (b.K-1))
    exact (ht.continuousAt.eventually_lt_const (show (a 0).U<0 from h₀.symm ▸ hg)).mono fun _ hu=>.inr ⟨he,hh,hu⟩
  exact hv.mono fun t ht=>.inr ⟨a t,⟨hb.hp,hb.hq,hb.hQ,hb.hL⟩,ht,hk t⟩
theorem start_any (h:Family p M N) (hd:Double p m):
    ∃b n,Family b M N ∧ Stout b M N ∧ carries p.make b n:=by
  obtain ⟨t,ht,hk,⟨n,hn⟩,hj⟩:=(h.frequent.and_eventually (h.shifts.and
    ((toField p M).eventually ((stays hd).and (Duet.Hyper.near_join hd.1.live))))).exists
  exact ⟨_,n,hk,ht,hn,hj⟩
end Chambers.Rock.Spring