import PorticoSoot261
open Set Filter Function
open scoped Topology ContDiff
noncomputable section
namespace Chambers.Portico
open Chambers.Affine Wheel
variable {f g:Coeff} {p q v w:Plane} {K:Set Plane} {x y t:ℝ}
namespace Compass
open Rock.Marina (Claim)
variable {M:Matrix2}
def forward (f:Coeff) (M:Matrix2):=(Rock.loose (read f M)).make
def Register (f:Coeff) (M:Matrix2):=Bearing f M ∧ Ready (read f M) ∧ Coal (forward f M)
lemma Bearing.unshift (h:Bearing f M) (hf:LeadingRegular f) (hr:Rock.Flat (read f M)):
    Hinge.Map f (forward f M):=by
  have hd:=det_inv_pos (h.regular hf).2
  exact Hinge.Map.thenDo (g:=read f M) ⟨_,_,change_spec _ _ _ hd.ne',hd⟩ ⟨_,_,Rock.extract hr,id_pos⟩
def Threat (f:Coeff):=Keyed f ∧ Corners.Room f 0 ∧ Hinge.Direct f 0 ∧ Claim f 0 ∧ tr f 0<0
lemma Threat.record (h:Threat f):∃M,Register f M:=by
  obtain ⟨⟨M,hm,he⟩,h₁,h₂,h₃,h₄⟩:=h
  obtain ⟨A,v,hf,hd⟩:=hm.unshift (leading_of_good_infinity h₁.inf) he.1
  let b:=Rock.loose (read f M)
  have hs:Hinge.Direct b.make (act A 0+v):=direct_push h₂ hf hd
  have hr:Pushes A v ((1:ℝ) • f) b.make:=by rw [one_smul];exact hf
  exact ⟨M,hm,he,b,rfl,judge_sink (h₃.move one_ne_zero hr)
    (Hinge.Aligned.height (fun q hn _=>hs _ hn)) ((hf.eigenvalues 0).1.trans_lt h₄) he.2⟩
lemma flat_limit (h:f∈closure {g|Ready g}):
    Rock.Flat f ∧ -(1/2)≤f 3 ∧ f 3≤0 ∧ 0≤(Tests.chart (Rock.loose f)).score:=by
  have hc:IsClosed {g:Coeff|Rock.Flat g ∧ -(1/2)≤g 3 ∧ g 3≤0 ∧ 0≤(1-g 3)*(1+2*g 3)^2*g 5+g 3*(1+g 3)*(g 4)^2}:=by
    unfold Rock.Flat
    repeat' apply IsClosed.inter
    all_goals first | apply isClosed_eq <;>fun_prop | apply isClosed_le (α:=ℝ) <;>fun_prop
  apply closure_minimal _ hc h
  exact fun _ h=>⟨h.1,h.2.1.le,h.2.2.1.le,h.2.2.2.1.le⟩
lemma packaged (h:Hearth f 0) (hm:Hinge.Map f (Rock.loose g).make)
    (hs:∃ᶠa in 𝓝 g,Ready a) (hv:∃ᶠa in 𝓝 (Rock.loose g).make,Coal a):Branded f 0:=by
  obtain ⟨he,hl,hr,hh⟩:=flat_limit (mem_closure_iff_frequently.mpr hs)
  obtain ⟨N,v,hd,hpos⟩:=hm
  have ha:=h.push hd hpos
  have hp:g 3≠0:=by
    have he:=leading_of_good_infinity ha.room.inf (1,0) (by simp)
    simpa [hom,Rock.loose,Offset.Raw.make] using he
  exact Branded.pull hd (mark (u:=Rock.loose g) ha ⟨hl,hr.lt_of_ne hp,hh⟩ (mem_closure_iff_frequently.mpr hv))
lemma read_cont (h:Bearing f M) (hf:LeadingRegular f):
    Tendsto (uncurry forward) (𝓝 (f,M)) (𝓝 (forward f M)):=by
  have hu:Continuous (fun f:Coeff=>(Rock.loose f).make):=by
    apply continuous_pi;intro i;fin_cases i <;>simp [Rock.loose,Offset.Raw.make,vel,hom] <;>fun_prop
  exact (hu.tendsto _).comp (h.cont hf).tendsto
lemma heap (h:Hearth f 0) (hk:∃ᶠp in 𝓝 (f,M),Register p.1 p.2):Branded f 0:=by
  have hm:Bearing f M:=(closure_minimal (fun _ h=>h.1) closed (mem_closure_iff_frequently.mpr hk))
  have hf:=leading_of_good_infinity h.room.inf
  have ht:=hm.cont hf
  have hs:∃ᶠg in 𝓝 (read f M),Ready g:=ht.tendsto.frequently (hk.mono fun _ h=>h.2.1)
  have hv:∃ᶠg in 𝓝 (forward f M),Coal g:=(read_cont hm hf).frequently (hk.mono fun _ h=>h.2.2)
  have he:Rock.Flat (read f M):=(flat_limit (mem_closure_iff_frequently.mpr hs)).1
  exact packaged (g:=read f M) h (hm.unshift hf he) hs hv
theorem burning (h:Hearth f 0) (hk:∃ᶠg in 𝓝 f,Threat g):Branded f 0:=by
  by_contra hn
  let S:=Metric.sphere (0:Plane) 1
  have hS:IsCompact S:=isCompact_sphere _ _
  have hp:∀ᶠg in 𝓝 f,∀M∈S×ˢS,¬Register g M:=(hS.prod hS).eventually_forall_of_forall_eventually
    (fun _ _=>not_frequently.mp (fun hi=>hn (heap h hi)))
  obtain ⟨_,hg,hp⟩:=(hk.and_eventually hp).exists
  obtain ⟨M,hM⟩:=hg.record
  exact hp _ ⟨by simpa [S] using hM.1.1,by simpa [S] using hM.1.2.1⟩ hM
end Compass
end Chambers.Portico
