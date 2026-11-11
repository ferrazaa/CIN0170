/* ControleElevador
 * Author: anton
 * Creation date: 03/11/2026
 */
MACHINE ControleElevador

SETS
    PORTAS = {aberta, fechada};
    DIRECOES = {subindo, descendo, parado}

VARIABLES
    andar, porta, direcao,
    pedidosInternos, chamadasSubida, chamadasDescida,
    peso, excessoPeso

INVARIANT
    andar : 1..5 &
    porta : PORTAS &
    direcao : DIRECOES &
    pedidosInternos <: 1..5 &
    chamadasSubida <: 1..4 &
    chamadasDescida <: 2..5 &
    (porta = aberta => direcao = parado) &
    peso : NATURAL &
    excessoPeso : BOOL &
    excessoPeso = bool(peso > 450)

INITIALISATION
    andar := 1 ||
    porta := fechada ||
    direcao := parado ||
    pedidosInternos := {} ||
    chamadasSubida := {} ||
    chamadasDescida := {} ||
    peso := 0 ||
    excessoPeso := FALSE

OPERATIONS

    controlador =
    BEGIN
        
        /* IMPEDE FUNCIONAMENTO CASO HAJA EXCESSO DE PESO */
        IF excessoPeso = TRUE
        THEN
            skip
        
        /* FECHA A PORTA ABERTA */
        ELSIF porta = aberta &
           (pedidosInternos /= {} or
            chamadasSubida /= {} or
            chamadasDescida /= {})
        THEN
            porta := fechada
            
        /* PARA E ABRE A PORTA */        
        ELSIF andar : pedidosInternos or
            (direcao /= descendo & andar : chamadasSubida) or
            (direcao /= subindo & andar : chamadasDescida)
        THEN
            direcao := parado ||
            porta := aberta ||
            pedidosInternos := pedidosInternos - {andar} ||
            chamadasSubida := chamadasSubida - {andar} ||
            chamadasDescida := chamadasDescida - {andar}
            
        /* CHEGA NOVA SOLICITACAO ENQUANTO PARADO */
        ELSIF direcao = parado
        THEN
            IF pedidosInternos /\ ((andar + 1)..5) /= {} or
               chamadasSubida /\ ((andar + 1)..5) /= {} or
               chamadasDescida /\ ((andar + 1)..5) /= {}
            THEN
                direcao := subindo
                
            ELSIF pedidosInternos /\ (1..(andar - 1)) /= {} or
                  chamadasSubida /\ (1..(andar - 1)) /= {} or
                  chamadasDescida /\ (1..(andar - 1)) /= {}
            THEN
                direcao := descendo
            END
        
        /* CONTINUA SUBINDO */
        ELSIF direcao = subindo & (pedidosInternos /\ ((andar + 1)..5) /= {} or
              chamadasSubida /\ ((andar + 1)..5) /= {} or
              chamadasDescida /\ ((andar + 1)..5) /= {}) & andar < 5
        THEN
            andar := andar + 1
        
        /* CONTINUA DESCENDO */
        ELSIF direcao = descendo & (pedidosInternos /\ (1..(andar - 1)) /= {} or
              chamadasSubida /\ (1..(andar - 1)) /= {} or
              chamadasDescida /\ (1..(andar - 1)) /= {}) & andar > 1
        THEN
            andar := andar - 1
            
        /* PARA SE NAO TIVER MAIS NENHUM PEDIDO */
        ELSE
            direcao := parado
        END
    END;
            

    /* SOLICITACAO NO PAINEL INTERNO */
    solicitarInterno(destino) =
    PRE
        destino : 1..5
    THEN
        pedidosInternos := pedidosInternos \/ {destino}
    END;
    
    cancelarInterno(destino) =
    PRE
        destino : pedidosInternos &
        card(pedidosInternos) > 1
    THEN
        pedidosInternos := pedidosInternos - {destino}
    END;
    
    abrirPorta =
    PRE
        porta = fechada &
        direcao = parado
    THEN
        porta := aberta
    END;
    
    fecharPorta =
    PRE
        porta = aberta
    THEN
        porta := fechada
    END;

    /* SOLICITACOES EM ALGUM PAINEL EXTERNO */
    solicitarSubida(pavimento) =
    PRE
        pavimento : 1..4
    THEN
        chamadasSubida := chamadasSubida \/ {pavimento}
    END;

    solicitarDescida(pavimento) =
    PRE
        pavimento : 2..5
    THEN
        chamadasDescida := chamadasDescida \/ {pavimento}
    END;
    
    
    /* CONTROLE DE PESO */
    atualizarPeso(novoPeso) =
    PRE
        novoPeso : NATURAL &
        porta = aberta
    THEN
        peso := novoPeso ||
        IF novoPeso > 450
        THEN
            excessoPeso := TRUE
        ELSE
            excessoPeso := FALSE
        END
    END

END
